// A native simulator for the NQL/TMBuilder `.tm` format, used by bb.nqltm when it is built.
//
//   tmrun <machine.tm> <max_steps>
//
// prints, on stdout:
//
//   halted 0|1
//   steps  <n>
//   head   <cell>
//   tape   <lo> <bits>          (the complete nonblank span; empty only for blank tape)
//
// The checks here need 10^9-10^11 steps. The Python simulator manages about 2e6 steps a
// second, this one about 3e8, which is the difference between a check that runs and one that
// does not.
//
// Build:  rustc -O -o tmrun tmrun.rs

use std::collections::HashMap;
use std::env;
use std::fs;
use std::io::{self, BufWriter, Write};
use std::process::exit;

fn main() {
    if let Err(error) = run() {
        eprintln!("{}", error);
        exit(2);
    }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        return Err("usage: tmrun <machine.tm> <max_steps>".into());
    }
    let text =
        fs::read_to_string(&args[1]).map_err(|e| format!("cannot read {}: {}", args[1], e))?;
    let max_steps: u64 = args[2]
        .parse()
        .map_err(|_| "max_steps must be a nonnegative 64-bit integer".to_string())?;

    // ---- parse: `name = w0 d0 next0 w1 d1 next1`, one state per line, first line is the entry
    let mut names: Vec<String> = Vec::new();
    let mut rows: Vec<(usize, Vec<&str>)> = Vec::new();
    let mut index: HashMap<String, i32> = HashMap::new();
    for (line_index, line) in text.lines().enumerate() {
        let lineno = line_index + 1;
        if line.trim().is_empty() {
            continue;
        }
        let context = format!("{}:{}", args[1], lineno);
        let (name, rhs) = line
            .split_once('=')
            .ok_or_else(|| format!("{}: expected name = w0 d0 next0 w1 d1 next1", context))?;
        let name = name.trim();
        if name.is_empty() || name == "HALT" || name.chars().any(char::is_whitespace) {
            return Err(format!(
                "{}: invalid state name {:?}; HALT is reserved",
                context, name
            ));
        }
        if index.contains_key(name) {
            return Err(format!("{}: duplicate state name {:?}", context, name));
        }
        let parts: Vec<&str> = rhs.split_whitespace().collect();
        if parts.len() != 6 {
            return Err(format!("{}: expected six transition tokens", context));
        }
        for base in [0, 3].iter().copied() {
            if parts[base] != "0" && parts[base] != "1" {
                return Err(format!(
                    "{}: invalid write symbol {:?}; expected 0 or 1",
                    context, parts[base]
                ));
            }
            if parts[base + 1] != "L" && parts[base + 1] != "R" {
                return Err(format!(
                    "{}: invalid direction {:?}; expected L or R",
                    context,
                    parts[base + 1]
                ));
            }
            if parts[base + 2].contains('=') {
                return Err(format!(
                    "{}: invalid target name {:?}",
                    context,
                    parts[base + 2]
                ));
            }
        }
        if names.len() >= i32::MAX as usize {
            return Err(format!(
                "{}: too many states for the native simulator",
                context
            ));
        }
        index.insert(name.to_string(), names.len() as i32);
        names.push(name.to_string());
        rows.push((lineno, parts));
    }
    if rows.is_empty() {
        return Err(format!(
            "{}: empty machine; expected at least one state",
            args[1]
        ));
    }

    // flat tables indexed by state*2 + symbol
    let n_states = names.len();
    let mut wt: Vec<u8> = vec![0; n_states * 2];
    let mut dt: Vec<i64> = vec![0; n_states * 2];
    let mut nt: Vec<i32> = vec![0; n_states * 2];
    for (q, (lineno, p)) in rows.iter().enumerate() {
        for sym in 0..2usize {
            let base = sym * 3;
            wt[q * 2 + sym] = if p[base] == "1" { 1 } else { 0 };
            dt[q * 2 + sym] = if p[base + 1] == "R" { 1 } else { -1 };
            nt[q * 2 + sym] = if p[base + 2] == "HALT" {
                -1
            } else {
                *index.get(p[base + 2]).ok_or_else(|| {
                    format!(
                        "{}:{}: unknown target {:?} in state {:?}; only HALT halts",
                        args[1],
                        lineno,
                        p[base + 2],
                        names[q]
                    )
                })?
            };
        }
    }

    // ---- run. The tape grows by doubling; `origin` is the cell number of index 0.
    let mut cap: usize = 1 << 20;
    let mut tape: Vec<u8> = vec![0; cap];
    let mut head: usize = cap / 2;
    let mut origin: i64 = -(head as i64);
    let mut q: i32 = 0;
    let mut steps: u64 = 0;
    let mut halted = false;

    while steps < max_steps && !halted {
        // the head moves one cell per step, so a chunk of m steps needs m cells of margin
        let margin = std::cmp::min(1u64 << 16, max_steps - steps) as usize;
        if head < margin || head + margin >= cap {
            let new_cap = cap * 2;
            let shift = cap / 2;
            let mut grown: Vec<u8> = vec![0; new_cap];
            grown[shift..shift + cap].copy_from_slice(&tape);
            tape = grown;
            head += shift;
            origin -= shift as i64;
            cap = new_cap;
            continue;
        }
        let mut budget = margin as u64;
        while budget > 0 {
            let i = (q as usize) * 2 + tape[head] as usize;
            tape[head] = wt[i];
            head = (head as i64 + dt[i]) as usize;
            q = nt[i];
            budget -= 1;
            if q < 0 {
                halted = true;
                break;
            }
        }
        steps += margin as u64 - budget;
    }

    report(&tape, origin, head as i64 + origin, halted, steps).map_err(|e| {
        format!(
            "cannot write complete simulator output: {}; check the output destination",
            e
        )
    })
}

fn report(tape: &[u8], origin: i64, head: i64, halted: bool, steps: u64) -> io::Result<()> {
    let cap = tape.len();
    let mut lo = 0usize;
    while lo < cap && tape[lo] == 0 {
        lo += 1;
    }
    let mut hi = cap;
    while hi > lo && tape[hi - 1] == 0 {
        hi -= 1;
    }
    let mut out = BufWriter::new(io::stdout().lock());
    writeln!(out, "halted {}", if halted { 1 } else { 0 })?;
    writeln!(out, "steps {}", steps)?;
    writeln!(out, "head {}", head)?;
    if lo < hi {
        write!(out, "tape {} ", lo as i64 + origin)?;
        // Bound temporary encoding memory, not the reported tape span.
        for chunk in tape[lo..hi].chunks(64 * 1024) {
            let bits: Vec<u8> = chunk.iter().map(|c| b'0' + c).collect();
            out.write_all(&bits)?;
        }
        writeln!(out)?;
    } else {
        writeln!(out, "tape 0 ")?;
    }
    out.flush()
}
