import BBRank.GoldbachOther42.Halts

/-! Audit of the actual 42-state endpoint. The gadget lemmas are the Lemoine development's on the same named states with this machine's exits; the routing, counter and search lemmas are new. The finite table and boot certificates are kernel-checked (`decide!`) and the two known exceptions are proved by `norm_num`, so `Lean.ofReduceBool` does not occur. -/

#check BBRank.GoldbachOther42.prime_run
#check BBRank.GoldbachOther42.composite_run
#check BBRank.GoldbachOther42.reset_tail
#check BBRank.GoldbachOther42.comp_next
#check BBRank.GoldbachOther42.exhaust_two
#check BBRank.GoldbachOther42.round_good
#check BBRank.GoldbachOther42.round_bad
#check BBRank.GoldbachOther42.round_halt
#check BBRank.GoldbachOther42.boot_steps
#check BBRank.GoldbachOther42.exception_5777
#check BBRank.GoldbachOther42.exception_5993
#check BBRank.GoldbachOther42.halts_iff_third_exception

example : Multi.Halts BBRank.GoldbachOther42.M42.machine (by decide : 0 < 42) ↔
    ¬ BBRank.GoldbachOther42.OnlyTwoExceptions := BBRank.GoldbachOther42.halts_iff_not_onlyTwoExceptions

/-- info: 'BBRank.GoldbachOther42.halts_iff_not_onlyTwoExceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.GoldbachOther42.halts_iff_not_onlyTwoExceptions
