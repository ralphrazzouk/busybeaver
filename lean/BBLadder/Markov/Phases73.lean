import BBLadder.Core.Oneoff
import BBLadder.Markov.Shapes73
import BBLadder.Markov.Program

/-!
# Block representation of program states, and the phase lemmas

`Rep b s`: the block `b` (leading blank included) represents the program state `s`. The
symbol counts give the registers; `g` and `w` are only meaningful at `yTop` and on entry to
`xNext` (elsewhere the machine has killed them), and the two subtractions need their
operands ordered (`B` left of `G` in the y-loop, `Z` left of `D` in the x-loop).

Symbols: 1 Z, 2 V, 3 W, 4 O (= d0), 5 D, 6 B, 7 G, 8 H, 9 X, 10 M.

Each phase lemma composes the generic macro lemmas with the generated shapes:
  `roundStart_run`: state 3 → state 13, registers `b := 0, d := d0, v := 3, h := 0`.
  `xTop_run`:       state 13 → state 27, `b += 3z, g := d, w := 3`.
-/

namespace BBLadder.Markov.M73

open Multi

abbrev Sym := Fin k

/-- Counts of the block, as program registers. -/
def regs (b : List Sym) : Program.Regs :=
  { z := b.count 1, v := b.count 2, w := b.count 3, d0 := b.count 4, d := b.count 5,
    b := b.count 6, g := b.count 7, h := b.count 8 }

/-- The block is well formed for the machine: a block, at least two cells, mark-free. -/
structure Good (b : List Sym) : Prop where
  blk : IsBlock b
  len : 1 < b.length
  noM : ∀ x ∈ b, x ≠ 10
  first : b.getD 1 default = 1

theorem Good.map_id (hb : Good b) (P : Sym) : b.map (fun s : Sym => if s = 10 then P else s) = b := by
  conv_rhs => rw [← List.map_id b]
  apply List.map_congr_left
  intro x hx
  simp [hb.noM x hx]

theorem Good.append_replicate (hb : Good b) (m : ℕ) (Q : Sym) (hQ : Q ≠ 0) (hQM : Q ≠ 10) :
    Good (b ++ List.replicate m Q) :=
  ⟨hb.blk.append_nonblank (by have := hb.len; omega) _ (by intro x hx; rw [List.eq_of_mem_replicate hx]; exact hQ),
   by simp; have := hb.len; omega,
   by intro x hx; rw [List.mem_append] at hx; rcases hx with hx | hx
      · exact hb.noM x hx
      · rw [List.eq_of_mem_replicate hx]; exact hQM,
   by rw [List.getD_eq_getElem _ _ (by simp; have := hb.len; omega), List.getElem_append_left hb.len,
        ← List.getD_eq_getElem _ default]; exact hb.first⟩

/-- Cells 0 and 1 of a good block are blank and Z, so counting any other symbol may skip them. -/
theorem Good.count_drop_two (hb : Good b) (s : Sym) (hs0 : s ≠ 0) (hs1 : s ≠ 1) : (b.drop 2).count s = b.count s := by
  have : b = b.take 2 ++ b.drop 2 := (List.take_append_drop _ _).symm
  conv_rhs => rw [this, List.count_append]
  have h0 : (b.take 2).count s = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨t, ht, hst⟩ := List.getElem_of_mem hmem
    have ht2 : t < 2 := by have := ht; rw [List.length_take] at this; omega
    rw [List.getElem_take, ← List.getD_eq_getElem _ default] at hst
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl
    · rw [hb.blk.head] at hst; exact hs0 hst.symm
    · rw [hb.first] at hst; exact hs1 hst.symm
  omega

theorem count_append_replicate (b : List Sym) (m : ℕ) (Q s : Sym) :
    (b ++ List.replicate m Q).count s = b.count s + if Q = s then m else 0 := by
  rw [List.count_append, List.count_replicate]
  simp [beq_iff_eq]

theorem count_append_replicate_ne (b : List Sym) (m : ℕ) (Q s : Sym) (h : Q ≠ s) :
    (b ++ List.replicate m Q).count s = b.count s := by
  rw [count_append_replicate, if_neg h, add_zero]

theorem count_append_replicate_self (b : List Sym) (m : ℕ) (Q : Sym) :
    (b ++ List.replicate m Q).count Q = b.count Q + m := by
  rw [count_append_replicate, if_pos rfl]

theorem count_map_of_fixed (f : Sym → Sym) (s : Sym) (hs : ∀ t, f t = s ↔ t = s) (l : List Sym) :
    (l.map f).count s = l.count s := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, hs a]

theorem count_map_eq_zero (f : Sym → Sym) (s : Sym) (hs : ∀ t, f t ≠ s) (l : List Sym) :
    (l.map f).count s = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, hs a, if_false, zero_add]

/-! ### Round start: kill B H D V; D := copy O; V := 3 -/

/-- The kill map of `rs.kill`: V, D, B, H ↦ X. -/
def killRS : Sym → Sym := fun s => if s = 2 then 9 else (if s = 5 then 9 else (if s = 6 then 9 else (if s = 8 then 9 else s)))

theorem roundStart_run (b : List Sym) (hb : Good b) :
    let b' := b.map killRS ++ List.replicate (b.count 4) 5 ++ List.replicate 3 2
    Good b' ∧ regs b' = { regs b with b := 0, d := b.count 4, v := 3, h := 0 } ∧
    ReachesM machine ⟨⟨3, by decide⟩, tapeAt b 1⟩ ⟨⟨13, by decide⟩, tapeAt b' 1⟩ := by
  intro b'
  -- kill
  have hk := kill_run machine _ _ _ killRS shape_rs_kill_sweep shape_rs_kill_home (by decide) b hb.blk hb.len
  have hb1 : Good (b.map killRS) := by
    refine ⟨?_, by simp; exact hb.len, ?_, by
      rw [List.getD_eq_getElem _ _ (by simp; exact hb.len), List.getElem_map, ← List.getD_eq_getElem _ default, hb.first]
      decide⟩
    · refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by simp; have := hb.len; omega), List.getElem_map,
          ← List.getD_eq_getElem _ default, hb.blk.head]; decide
      · intro j hj0 hjl
        rw [List.length_map] at hjl
        rw [List.getD_eq_getElem _ _ (by simp; exact hjl), List.getElem_map, ← List.getD_eq_getElem _ default]
        exact shape_rs_kill_sweep.keeps _ (hb.blk.body j hj0 hjl)
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := hb.noM y hy
      unfold killRS; split_ifs <;> first | decide | exact this
  -- copy O → D
  have hc := copy_run machine 4 5 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨5, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ (fun _ => ⟨6, by decide⟩) 1 (by decide)
    shape_rs_copyD_find (fun i hi => absurd hi (by omega)) shape_rs_copyD_a0 shape_rs_copyD_home
    shape_rs_copyD_unmark ((b.map killRS).count 4) (b.map killRS) hb1.blk rfl hb1.len
  rw [hb1.map_id, Nat.one_mul] at hc
  have hb2 : Good (b.map killRS ++ List.replicate ((b.map killRS).count 4) 5) :=
    hb1.append_replicate _ 5 (by decide) (by decide)
  -- V := 3
  have ha := append_run machine 2 ⟨12, by decide⟩ ⟨13, by decide⟩
    (fun i => if i = 0 then ⟨9, by decide⟩ else if i = 1 then ⟨10, by decide⟩ else ⟨11, by decide⟩) 3 (by decide)
    (by intro i hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · simpa using shape_rs_V_a0
        · simpa using shape_rs_V_a1)
    (by simpa using shape_rs_V_a2) shape_rs_V_home (by decide) _ hb2.blk hb2.len
  simp only [if_true] at ha
  -- counts of the killed block
  have hcount4 : (b.map killRS).count 4 = b.count 4 := count_map_of_fixed killRS 4 (by decide) b
  have hc1 : (b.map killRS).count 1 = b.count 1 := count_map_of_fixed killRS 1 (by decide) b
  have hc3 : (b.map killRS).count 3 = b.count 3 := count_map_of_fixed killRS 3 (by decide) b
  have hc7 : (b.map killRS).count 7 = b.count 7 := count_map_of_fixed killRS 7 (by decide) b
  have hc2 : (b.map killRS).count 2 = 0 := count_map_eq_zero killRS 2 (by decide) b
  have hc5 : (b.map killRS).count 5 = 0 := count_map_eq_zero killRS 5 (by decide) b
  have hc6 : (b.map killRS).count 6 = 0 := count_map_eq_zero killRS 6 (by decide) b
  have hc8 : (b.map killRS).count 8 = 0 := count_map_eq_zero killRS 8 (by decide) b
  refine ⟨?_, ?_, ?_⟩
  · have := hb2.append_replicate 3 2 (by decide) (by decide)
    rw [hcount4] at this; exact this
  · simp only [regs, b', count_append_replicate, hcount4, hc1, hc2, hc3, hc5, hc6, hc7, hc8]
    simp (config := { decide := true })
  · rw [hcount4] at hc ha
    exact (hk.trans machine hc).trans machine ha

/-! ### x-loop top: B += 3z; G := copy D; W := 3 -/

theorem xTop_run (b : List Sym) (hb : Good b) :
    let b' := b ++ List.replicate (3 * b.count 1) 6 ++ List.replicate (b.count 5) 7 ++ List.replicate 3 3
    Good b' ∧ regs b' = { regs b with b := b.count 6 + 3 * b.count 1, g := b.count 7 + b.count 5, w := b.count 3 + 3 } ∧
    ReachesM machine ⟨⟨13, by decide⟩, tapeAt b 1⟩ ⟨⟨27, by decide⟩, tapeAt b' 1⟩ := by
  intro b'
  -- B += 3 Z
  have hcB := copy_run machine 1 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨13, by decide⟩ ⟨17, by decide⟩ ⟨18, by decide⟩ ⟨19, by decide⟩
    (fun i => if i = 0 then ⟨14, by decide⟩ else if i = 1 then ⟨15, by decide⟩ else ⟨16, by decide⟩) 3 (by decide)
    (by simpa using shape_xl_B_find)
    (by intro i hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · simpa using shape_xl_B_a0
        · simpa using shape_xl_B_a1)
    (by simpa using shape_xl_B_a2) shape_xl_B_home shape_xl_B_unmark (b.count 1) b hb.blk rfl hb.len
  rw [hb.map_id] at hcB
  have hb1 : Good (b ++ List.replicate (3 * b.count 1) 6) := hb.append_replicate _ 6 (by decide) (by decide)
  -- G := copy D
  have hcG := copy_run machine 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨19, by decide⟩ ⟨21, by decide⟩ ⟨22, by decide⟩ ⟨23, by decide⟩ (fun _ => ⟨20, by decide⟩) 1 (by decide)
    shape_xl_G_find (fun i hi => absurd hi (by omega)) shape_xl_G_a0 shape_xl_G_home shape_xl_G_unmark
    ((b ++ List.replicate (3 * b.count 1) 6).count 5) _ hb1.blk rfl hb1.len
  rw [hb1.map_id, Nat.one_mul] at hcG
  have hc5 : (b ++ List.replicate (3 * b.count 1) 6).count 5 = b.count 5 := by
    rw [count_append_replicate]; simp (config := { decide := true })
  rw [hc5] at hcG
  have hb2 : Good (b ++ List.replicate (3 * b.count 1) 6 ++ List.replicate (b.count 5) 7) :=
    hb1.append_replicate _ 7 (by decide) (by decide)
  -- W := 3
  have ha := append_run machine 3 ⟨26, by decide⟩ ⟨27, by decide⟩
    (fun i => if i = 0 then ⟨23, by decide⟩ else if i = 1 then ⟨24, by decide⟩ else ⟨25, by decide⟩) 3 (by decide)
    (by intro i hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · simpa using shape_xl_W_a0
        · simpa using shape_xl_W_a1)
    (by simpa using shape_xl_W_a2) shape_xl_W_home (by decide) _ hb2.blk hb2.len
  simp only [if_true] at ha
  refine ⟨hb2.append_replicate 3 3 (by decide) (by decide), ?_, (hcB.trans machine hcG).trans machine ha⟩
  simp only [regs, b', count_append_replicate]
  simp (config := { decide := true })


/-! ### Helpers for the ordering invariants -/

theorem _root_.Multi.PleftQ.append_of_ne {P Q : Sym} {b : List Sym} (hb : PleftQ P Q b) (t : List Sym)
    (ht : ∀ x ∈ t, x ≠ P) : PleftQ P Q (b ++ t) := by
  intro i j hi hj hP hQ
  rw [List.length_append] at hi hj
  by_cases hiL : i < b.length
  · rw [List.getElem_append_left hiL] at hP
    by_cases hjL : j < b.length
    · rw [List.getElem_append_left hjL] at hQ
      exact hb i j hiL hjL hP hQ
    · omega
  · exfalso
    rw [List.getElem_append_right (not_lt.mp hiL)] at hP
    exact ht _ (List.getElem_mem _) hP

theorem _root_.Multi.PleftQ.append_replicate_Q {P Q : Sym} {b : List Sym} (hb : PleftQ P Q b) (m : ℕ) (hPQ : P ≠ Q) :
    PleftQ P Q (b ++ List.replicate m Q) :=
  hb.append_of_ne _ (by intro x hx; rw [List.eq_of_mem_replicate hx]; exact Ne.symm hPQ)

theorem _root_.Multi.PleftQ.of_count_zero {P Q : Sym} {b : List Sym} (h : b.count Q = 0) : PleftQ P Q b := by
  intro i j _ hj _ hQ
  exfalso
  rw [List.count_eq_zero] at h
  exact h (hQ ▸ List.getElem_mem hj)

/-- Killing `Q` cells preserves the left-of ordering of any two other symbols. -/
theorem _root_.Multi.Killed.pleftQ_other {Q X P R : Sym} {d : ℕ} {b b' : List Sym} (h : Killed Q X d b b')
    (hPX : P ≠ X) (hRX : R ≠ X) (hb : PleftQ P R b) : PleftQ P R b' := by
  intro i j hi hj hP hR
  rw [h.len] at hi hj
  exact hb i j hi hj (by rw [← h.eq_of_ne_X i hi (by rw [hP]; exact hPX)]; exact hP)
    (by rw [← h.eq_of_ne_X j hj (by rw [hR]; exact hRX)]; exact hR)

theorem _root_.Multi.Killed.good {Q : Sym} {d : ℕ} {b b' : List Sym} (h : Killed Q 9 d b b') (hb : Good b)
    (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) : Good b' := by
  refine ⟨h.isBlock hb.blk hQ (by decide), by rw [h.len]; exact hb.len, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < b.length := by rw [← h.len]; exact hi
    by_cases hne : b'[i] = b[i]
    · rw [hne]; exact hb.noM _ (List.getElem_mem _)
    · rw [(h.pt i hi' hne).2]; decide
  · have h1 : 1 < b.length := hb.len
    rw [List.getD_eq_getElem _ _ (by rw [h.len]; exact h1)]
    rw [h.eq_of_ne_Q 1 h1 (by rw [← List.getD_eq_getElem _ default, hb.first]; exact Ne.symm hQ1),
      ← List.getD_eq_getElem _ default]
    exact hb.first

/-! ### y-loop top -/

/-- Outcomes of one y-loop iteration, from state 27 at home. -/
theorem yTop_run (b : List Sym) (hb : Good b) (hord : PleftQ 6 7 b) (hord15 : PleftQ 1 5 b) :
    -- hit, fewer than two earlier hits: to xNext (45) with one more H
    (b.count 7 = 0 → b.count 8 ≤ 1 →
      ReachesM machine ⟨⟨27, by decide⟩, tapeAt b 1⟩ ⟨⟨45, by decide⟩, tapeAt (b ++ [8]) 1⟩) ∧
    -- hit, third one: halt
    (b.count 7 = 0 → 2 ≤ b.count 8 → HaltsFrom machine ⟨⟨27, by decide⟩, tapeAt b 1⟩) ∧
    -- no hit, g + w < b: every G killed, to xNext (45)
    (0 < b.count 7 → b.count 7 + b.count 3 < b.count 6 →
      ∃ b', Good b' ∧ PleftQ 1 5 b' ∧ ReachesM machine ⟨⟨27, by decide⟩, tapeAt b 1⟩ ⟨⟨45, by decide⟩, tapeAt b' 1⟩ ∧
        ∀ s, s ≠ 7 → s ≠ 9 → b'.count s = b.count s) ∧
    -- no hit, g + w ≥ b: back to yTop (27) with g := g + w − b, w := w + 2
    (0 < b.count 7 → b.count 6 ≤ b.count 7 + b.count 3 →
      ∃ b', Good b' ∧ PleftQ 6 7 b' ∧ PleftQ 1 5 b' ∧ ReachesM machine ⟨⟨27, by decide⟩, tapeAt b 1⟩ ⟨⟨27, by decide⟩, tapeAt b' 1⟩ ∧
        b'.count 7 + b.count 6 = b.count 7 + b.count 3 ∧ b'.count 3 = b.count 3 + 2 ∧
        ∀ s, s ≠ 7 → s ≠ 9 → s ≠ 3 → b'.count s = b.count s) := by
  have hzt := zero_test_run machine 7 (by decide) _ _ _ _ shape_yl_test_scan shape_yl_test_home b hb.blk hb.len
  have hhit := hitchain_run machine 8 (by decide) _ _ _ _ _ shape_hit_home0 shape_hit_c1 shape_hit_c2_halt
    shape_hit_c2_blank shape_hit_c2_skip shape_hit_home b hb.blk hb.len (b.length - 1) (by have := hb.len; omega)
  refine ⟨fun hg hh => ?_, fun hg hh => ?_, fun hg hlt => ?_, fun hg hle => ?_⟩
  · exact (hzt.2 hg).trans machine (hhit.1 hh)
  · exact HaltsFrom.of_reaches machine (hzt.2 hg) (hhit.2 hh)
  · -- G += W then G −= B fails
    have hnz := hzt.1 hg
    have hcW := copy_run machine 3 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨33, by decide⟩ ⟨35, by decide⟩ ⟨36, by decide⟩ ⟨37, by decide⟩ (fun _ => ⟨34, by decide⟩) 1 (by decide)
      shape_yl_addW_find (fun i hi => absurd hi (by omega)) shape_yl_addW_a0 shape_yl_addW_home shape_yl_addW_unmark
      (b.count 3) b hb.blk rfl hb.len
    rw [hb.map_id, Nat.one_mul] at hcW
    set b1 := b ++ List.replicate (b.count 3) 7 with hb1
    have hb1g : Good b1 := hb.append_replicate _ 7 (by decide) (by decide)
    have hord1 : PleftQ 6 7 b1 := hord.append_replicate_Q _ (by decide)
    have hc6 : b1.count 6 = b.count 6 := by rw [hb1, count_append_replicate]; simp (config := { decide := true })
    have hc7 : b1.count 7 = b.count 7 + b.count 3 := by rw [hb1, count_append_replicate]; simp
    have hsub := sub_run machine 6 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ⟨37, by decide⟩ ⟨39, by decide⟩ ⟨40, by decide⟩ ⟨41, by decide⟩ ⟨42, by decide⟩ ⟨45, by decide⟩
      (fun _ => ⟨38, by decide⟩) 1 (by decide)
      shape_yl_subB_find (fun i hi => absurd hi (by omega)) shape_yl_subB_k0 shape_yl_subB_home
      shape_yl_subB_unmark_ok shape_yl_subB_unmark_fail (b1.count 6) b1 hb1g.blk rfl hb1g.len hord1
    rw [Nat.one_mul] at hsub
    obtain ⟨b2, hk, hr⟩ := hsub.2 (by omega)
    have hb2g : Good b2 := hk.good hb1g (by decide) (by decide)
    rw [hb2g.map_id] at hr
    have hord15b : PleftQ 1 5 b2 :=
      hk.pleftQ_other (by decide) (by decide) (hord15.append_of_ne _ (by intro x hx; rw [List.eq_of_mem_replicate hx]; decide))
    refine ⟨b2, hb2g, hord15b, (hnz.trans machine hcW).trans machine hr, ?_⟩
    intro s hs7 hs9
    rw [hk.other s hs7 hs9, hb1, count_append_replicate]
    simp [hs7.symm]
  · -- G += W, G −= B succeeds, W += 2
    have hnz := hzt.1 hg
    have hcW := copy_run machine 3 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨33, by decide⟩ ⟨35, by decide⟩ ⟨36, by decide⟩ ⟨37, by decide⟩ (fun _ => ⟨34, by decide⟩) 1 (by decide)
      shape_yl_addW_find (fun i hi => absurd hi (by omega)) shape_yl_addW_a0 shape_yl_addW_home shape_yl_addW_unmark
      (b.count 3) b hb.blk rfl hb.len
    rw [hb.map_id, Nat.one_mul] at hcW
    set b1 := b ++ List.replicate (b.count 3) 7 with hb1
    have hb1g : Good b1 := hb.append_replicate _ 7 (by decide) (by decide)
    have hord1 : PleftQ 6 7 b1 := hord.append_replicate_Q _ (by decide)
    have hc6 : b1.count 6 = b.count 6 := by rw [hb1, count_append_replicate]; simp (config := { decide := true })
    have hc7 : b1.count 7 = b.count 7 + b.count 3 := by rw [hb1, count_append_replicate]; simp
    have hsub := sub_run machine 6 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ⟨37, by decide⟩ ⟨39, by decide⟩ ⟨40, by decide⟩ ⟨41, by decide⟩ ⟨42, by decide⟩ ⟨45, by decide⟩
      (fun _ => ⟨38, by decide⟩) 1 (by decide)
      shape_yl_subB_find (fun i hi => absurd hi (by omega)) shape_yl_subB_k0 shape_yl_subB_home
      shape_yl_subB_unmark_ok shape_yl_subB_unmark_fail (b1.count 6) b1 hb1g.blk rfl hb1g.len hord1
    rw [Nat.one_mul] at hsub
    obtain ⟨b2, hk, hr⟩ := hsub.1 (by omega)
    have hb2g : Good b2 := hk.good hb1g (by decide) (by decide)
    rw [hb2g.map_id] at hr
    have hord2 : PleftQ 6 7 b2 := hk.pleftQ (by decide) (by decide) hord1
    have hord15b : PleftQ 1 5 b2 :=
      hk.pleftQ_other (by decide) (by decide) (hord15.append_of_ne _ (by intro x hx; rw [List.eq_of_mem_replicate hx]; decide))
    have ha := append_run machine 3 ⟨44, by decide⟩ ⟨27, by decide⟩
      (fun i => if i = 0 then ⟨42, by decide⟩ else ⟨43, by decide⟩) 2 (by decide)
      (fun i hi => by have h0 : i = 0 := (by omega); subst h0; exact shape_yl_W2_a0)
      (by simpa using shape_yl_W2_a1) shape_yl_W2_home (by decide) b2 hb2g.blk hb2g.len
    simp only [if_true] at ha
    refine ⟨b2 ++ List.replicate 2 3, hb2g.append_replicate 2 3 (by decide) (by decide),
      hord2.append_of_ne _ (by intro x hx; rw [List.eq_of_mem_replicate hx]; decide),
      hord15b.append_of_ne _ (by intro x hx; rw [List.eq_of_mem_replicate hx]; decide),
      ((hnz.trans machine hcW).trans machine hr).trans machine ha, ?_, ?_, ?_⟩
    · rw [count_append_replicate]; simp (config := { decide := true })
      have := hk.cQ; rw [hc6, hc7] at this; omega
    · rw [count_append_replicate]; simp
      exact hk.other 3 (by decide) (by decide) |>.trans (by rw [hb1, count_append_replicate]; simp (config := { decide := true }))
    · intro s hs7 hs9 hs3
      rw [count_append_replicate, if_neg (Ne.symm hs3), add_zero, hk.other s hs7 hs9, hb1, count_append_replicate,
        if_neg (Ne.symm hs7), add_zero]


/-! ### x-loop next: kill W G; D += V; D −= 3Z (fail → round end); V += 2 -/

/-- The kill map of `xn.kill`: W, G ↦ X. -/
def killXN : Sym → Sym := fun s => if s = 3 then 9 else (if s = 7 then 9 else s)

theorem xNext_run (b : List Sym) (hb : Good b) (hord : PleftQ 1 5 b) (hz : 2 ≤ b.count 1) :
    -- d + v ≥ 3z: back to xTop (13) with d := d + v − 3z, v := v + 2
    (3 * b.count 1 ≤ b.count 5 + b.count 2 →
      ∃ b', Good b' ∧ PleftQ 1 5 b' ∧ ReachesM machine ⟨⟨45, by decide⟩, tapeAt b 1⟩ ⟨⟨13, by decide⟩, tapeAt b' 1⟩ ∧
        b'.count 5 + 3 * b.count 1 = b.count 5 + b.count 2 ∧ b'.count 2 = b.count 2 + 2 ∧
        b'.count 1 = b.count 1 ∧ b'.count 4 = b.count 4 ∧ b'.count 6 = b.count 6 ∧ b'.count 8 = b.count 8 ∧
        b'.count 7 = 0 ∧ b'.count 3 = 0) ∧
    -- d + v < 3z: round end, to roundStart (3) with z := z + 1, d0 := d0 + 2(z+1) − 4
    (b.count 5 + b.count 2 < 3 * b.count 1 →
      ∃ b', Good b' ∧ ReachesM machine ⟨⟨45, by decide⟩, tapeAt b 1⟩ ⟨⟨3, by decide⟩, tapeAt b' 1⟩ ∧
        b'.count 1 = b.count 1 + 1 ∧ b'.count 4 + 4 = b.count 4 + 2 * (b.count 1 + 1) ∧
        b'.count 7 = 0 ∧ b'.count 3 = 0) := by
  -- kill W G
  have hk := kill_run machine _ _ _ killXN shape_xn_kill_sweep shape_xn_kill_home (by decide) b hb.blk hb.len
  have hb1g : Good (b.map killXN) := by
    refine ⟨?_, by rw [List.length_map]; exact hb.len, ?_, by
      rw [List.getD_eq_getElem _ _ (by simp; exact hb.len), List.getElem_map, ← List.getD_eq_getElem _ default, hb.first]
      decide⟩
    · refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by simp; have := hb.len; omega), List.getElem_map,
          ← List.getD_eq_getElem _ default, hb.blk.head]; decide
      · intro j hj0 hjl
        rw [List.length_map] at hjl
        rw [List.getD_eq_getElem _ _ (by simp; exact hjl), List.getElem_map, ← List.getD_eq_getElem _ default]
        exact shape_xn_kill_sweep.keeps _ (hb.blk.body j hj0 hjl)
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := hb.noM y hy
      unfold killXN; split_ifs <;> first | decide | exact this
  have hord1 : PleftQ 1 5 (b.map killXN) := by
    intro i j hi hj hP hQ
    rw [List.length_map] at hi hj
    rw [List.getElem_map] at hP hQ
    have hP' : b[i] = 1 := by unfold killXN at hP; split_ifs at hP <;> first | exact absurd hP (by decide) | exact hP
    have hQ' : b[j] = 5 := by unfold killXN at hQ; split_ifs at hQ <;> first | exact absurd hQ (by decide) | exact hQ
    exact hord i j hi hj hP' hQ'
  have c1 : (b.map killXN).count 1 = b.count 1 := count_map_of_fixed killXN 1 (by decide) b
  have c2 : (b.map killXN).count 2 = b.count 2 := count_map_of_fixed killXN 2 (by decide) b
  have c4 : (b.map killXN).count 4 = b.count 4 := count_map_of_fixed killXN 4 (by decide) b
  have c5 : (b.map killXN).count 5 = b.count 5 := count_map_of_fixed killXN 5 (by decide) b
  have c6 : (b.map killXN).count 6 = b.count 6 := count_map_of_fixed killXN 6 (by decide) b
  have c8 : (b.map killXN).count 8 = b.count 8 := count_map_of_fixed killXN 8 (by decide) b
  have c7 : (b.map killXN).count 7 = 0 := count_map_eq_zero killXN 7 (by decide) b
  have c3 : (b.map killXN).count 3 = 0 := count_map_eq_zero killXN 3 (by decide) b
  -- D += V
  have hcV := copy_run machine 2 5 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨47, by decide⟩ ⟨49, by decide⟩ ⟨50, by decide⟩ ⟨51, by decide⟩ (fun _ => ⟨48, by decide⟩) 1 (by decide)
    shape_xn_addV_find (fun i hi => absurd hi (by omega)) shape_xn_addV_a0 shape_xn_addV_home shape_xn_addV_unmark
    ((b.map killXN).count 2) (b.map killXN) hb1g.blk rfl hb1g.len
  rw [hb1g.map_id, Nat.one_mul] at hcV
  set b2 := (b.map killXN) ++ List.replicate ((b.map killXN).count 2) 5 with hb2
  have hb2g : Good b2 := hb1g.append_replicate _ 5 (by decide) (by decide)
  have hord2 : PleftQ 1 5 b2 := hord1.append_replicate_Q _ (by decide)
  have d1 : b2.count 1 = b.count 1 := by rw [hb2, count_append_replicate_ne _ _ _ _ (by decide), c1]
  have d2 : b2.count 2 = b.count 2 := by rw [hb2, count_append_replicate_ne _ _ _ _ (by decide), c2]
  have d4 : b2.count 4 = b.count 4 := by rw [hb2, count_append_replicate_ne _ _ _ _ (by decide), c4]
  have d5 : b2.count 5 = b.count 5 + b.count 2 := by rw [hb2, count_append_replicate_self, c5, c2]
  have d6 : b2.count 6 = b.count 6 := by rw [hb2, count_append_replicate_ne _ _ _ _ (by decide), c6]
  have d8 : b2.count 8 = b.count 8 := by rw [hb2, count_append_replicate_ne _ _ _ _ (by decide), c8]
  have d7 : b2.count 7 = 0 := by rw [hb2, count_append_replicate_ne _ _ _ _ (by decide), c7]
  have d3 : b2.count 3 = 0 := by rw [hb2, count_append_replicate_ne _ _ _ _ (by decide), c3]
  -- D −= 3Z
  have hsub := sub_run machine 1 5 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    ⟨51, by decide⟩ ⟨55, by decide⟩ ⟨56, by decide⟩ ⟨57, by decide⟩ ⟨58, by decide⟩ ⟨61, by decide⟩
    (fun i => if i = 0 then ⟨52, by decide⟩ else if i = 1 then ⟨53, by decide⟩ else ⟨54, by decide⟩) 3 (by decide)
    (by simpa using shape_xn_sub3z_find)
    (fun i hi => by
      have : i = 0 ∨ i = 1 := (by omega)
      rcases this with rfl | rfl
      · simpa using shape_xn_sub3z_k0
      · simpa using shape_xn_sub3z_k1)
    (by simpa using shape_xn_sub3z_k2) shape_xn_sub3z_home shape_xn_sub3z_unmark_ok shape_xn_sub3z_unmark_fail
    (b2.count 1) b2 hb2g.blk rfl hb2g.len hord2
  have hpre : ReachesM machine ⟨⟨45, by decide⟩, tapeAt b 1⟩ ⟨⟨51, by decide⟩, tapeAt b2 1⟩ := hk.trans machine hcV
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · obtain ⟨b3, hk3, hr3⟩ := hsub.1 (by rw [d1, d5]; exact hle)
    have hb3g : Good b3 := hk3.good hb2g (by decide) (by decide)
    rw [hb3g.map_id] at hr3
    have hord3 : PleftQ 1 5 b3 := hk3.pleftQ (by decide) (by decide) hord2
    -- V += 2
    have ha := append_run machine 2 ⟨60, by decide⟩ ⟨13, by decide⟩
      (fun i => if i = 0 then ⟨58, by decide⟩ else ⟨59, by decide⟩) 2 (by decide)
      (fun i hi => by have h0 : i = 0 := (by omega); subst h0; exact shape_xn_V2_a0)
      (by simpa using shape_xn_V2_a1) shape_xn_V2_home (by decide) b3 hb3g.blk hb3g.len
    simp only [if_true] at ha
    refine ⟨b3 ++ List.replicate 2 2, hb3g.append_replicate 2 2 (by decide) (by decide),
      hord3.append_of_ne _ (by intro x hx; rw [List.eq_of_mem_replicate hx]; decide),
      (hpre.trans machine hr3).trans machine ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [count_append_replicate_ne _ _ _ _ (by decide)]; have := hk3.cQ; rw [d1, d5] at this; omega
    · rw [count_append_replicate_self, hk3.other 2 (by decide) (by decide), d2]
    · rw [count_append_replicate_ne _ _ _ _ (by decide), hk3.other 1 (by decide) (by decide), d1]
    · rw [count_append_replicate_ne _ _ _ _ (by decide), hk3.other 4 (by decide) (by decide), d4]
    · rw [count_append_replicate_ne _ _ _ _ (by decide), hk3.other 6 (by decide) (by decide), d6]
    · rw [count_append_replicate_ne _ _ _ _ (by decide), hk3.other 8 (by decide) (by decide), d8]
    · rw [count_append_replicate_ne _ _ _ _ (by decide), hk3.other 7 (by decide) (by decide), d7]
    · rw [count_append_replicate_ne _ _ _ _ (by decide), hk3.other 3 (by decide) (by decide), d3]
  · -- round end
    obtain ⟨b3, hk3, hr3⟩ := hsub.2 (by rw [d1, d5]; exact hlt)
    have hb3g : Good b3 := hk3.good hb2g (by decide) (by decide)
    rw [hb3g.map_id] at hr3
    have e1 : b3.count 1 = b.count 1 := by rw [hk3.other 1 (by decide) (by decide), d1]
    have e4 : b3.count 4 = b.count 4 := by rw [hk3.other 4 (by decide) (by decide), d4]
    have e7 : b3.count 7 = 0 := by rw [hk3.other 7 (by decide) (by decide), d7]
    have e3 : b3.count 3 = 0 := by rw [hk3.other 3 (by decide) (by decide), d3]
    -- Z += 1
    have haZ := append_run machine 1 ⟨62, by decide⟩ ⟨63, by decide⟩ (fun _ => ⟨61, by decide⟩) 1 (by decide)
      (fun i hi => absurd hi (by omega)) shape_re_Z_a0 shape_re_Z_home (by decide) b3 hb3g.blk hb3g.len
    set b4 := b3 ++ List.replicate 1 1 with hb4
    have hb4g : Good b4 := hb3g.append_replicate 1 1 (by decide) (by decide)
    have f1 : b4.count 1 = b.count 1 + 1 := by rw [hb4, count_append_replicate_self, e1]
    have f4 : b4.count 4 = b.count 4 := by rw [hb4, count_append_replicate_ne _ _ _ _ (by decide), e4]
    have f7 : b4.count 7 = 0 := by rw [hb4, count_append_replicate_ne _ _ _ _ (by decide), e7]
    have f3 : b4.count 3 = 0 := by rw [hb4, count_append_replicate_ne _ _ _ _ (by decide), e3]
    -- D0 += 2Z
    have hcO := copy_run machine 1 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨63, by decide⟩ ⟨66, by decide⟩ ⟨67, by decide⟩ ⟨68, by decide⟩
      (fun i => if i = 0 then ⟨64, by decide⟩ else ⟨65, by decide⟩) 2 (by decide)
      (by simpa using shape_re_O_find)
      (fun i hi => by have h0 : i = 0 := (by omega); subst h0; exact shape_re_O_a0)
      (by simpa using shape_re_O_a1) shape_re_O_home shape_re_O_unmark (b4.count 1) b4 hb4g.blk rfl hb4g.len
    rw [hb4g.map_id] at hcO
    set b5 := b4 ++ List.replicate (2 * b4.count 1) 4 with hb5
    have hb5g : Good b5 := hb4g.append_replicate _ 4 (by decide) (by decide)
    have g1 : b5.count 1 = b.count 1 + 1 := by rw [hb5, count_append_replicate_ne _ _ _ _ (by decide), f1]
    have g4 : b5.count 4 = b.count 4 + 2 * (b.count 1 + 1) := by rw [hb5, count_append_replicate_self, f4, f1]
    have g7 : b5.count 7 = 0 := by rw [hb5, count_append_replicate_ne _ _ _ _ (by decide), f7]
    have g3 : b5.count 3 = 0 := by rw [hb5, count_append_replicate_ne _ _ _ _ (by decide), f3]
    -- D0 −= 4: the kill chain from index 2 (cell 1 is Z, not O)
    have hcell1 : b5.getD 1 default ≠ 4 := by rw [hb5g.first]; decide
    have hskip1 := scan_skip' machine ⟨68, by decide⟩ 4 shape_re_O4_k0.skip b5 hb5g.blk 1 1 (le_refl _)
      (by have := hb5g.len; omega) (fun t ht1 ht2 => by have : t = 1 := (by omega); subst this; exact hcell1)
    have hchain := killchain_run machine 4 9 (by decide) (by decide) (by decide) ⟨72, by decide⟩ ⟨72, by decide⟩
      (fun i => if i = 0 then ⟨68, by decide⟩ else if i = 1 then ⟨69, by decide⟩ else if i = 2 then ⟨70, by decide⟩ else ⟨71, by decide⟩)
      4 4 0 (by omega) (by decide)
      (fun i _ hi => by
        have : i = 0 ∨ i = 1 ∨ i = 2 := (by omega)
        rcases this with rfl | rfl | rfl
        · simpa using shape_re_O4_k0
        · simpa using shape_re_O4_k1
        · simpa using shape_re_O4_k2)
      (by simpa using shape_re_O4_k3) b5 2 hb5g.blk (le_refl _) (by have := hb5g.len; omega)
    have hcount_drop : (b5.drop 2).count 4 = b5.count 4 := hb5g.count_drop_two 4 (by decide) (by decide)
    rw [hcount_drop] at hchain
    obtain ⟨b6, idx, hk6, hidx1, hidx2, hr6⟩ := hchain.1 (by omega)
    have hb6g : Good b6 := hk6.good hb5g (by decide) (by decide)
    have hhome := home_any machine _ _ shape_re_O4_home b6 hb6g.blk idx (by rw [hk6.len]; exact hidx2)
    refine ⟨b6, hb6g, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((((hpre.trans machine hr3).trans machine haZ).trans machine hcO).trans machine
        ((ReachesM.of_steps machine hskip1).trans machine hr6)).trans machine hhome
    · rw [hk6.other 1 (by decide) (by decide), g1]
    · have := hk6.cQ; omega
    · rw [hk6.other 7 (by decide) (by decide), g7]
    · rw [hk6.other 3 (by decide) (by decide), g3]

end BBLadder.Markov.M73
