import BBLadder.Core.Macros2

/-!
# The `copy` macro

`copy P Q k`: for each cell of `P`, append `k` cells of `Q` (the source is preserved by
marking it `Mk` and unmarking at the end). States: `find` (scan for `P`, mark it, go to the
append chain; at the end blank go left to `unmark`), `a₀ … a_{k-1}` (skip right, write `Q`;
the last moves left to `home`), `home` (back to index 1, then `find`), `unmark` (sweep left
restoring `Mk ↦ P`, then right to `nxt`).

`copy_run`: from `find` at home on a block `b`, the machine reaches `nxt` at home on
`b.map f ++ replicate (k · count P b) Q`, where `f` restores marks. When `b` contains no
mark this is `b ++ replicate (k · count P b) Q`.
-/

namespace Multi

variable {n k : ℕ} [Inhabited (Fin k)]

open Turing

/-- Reachability in finitely many machine steps. -/
def ReachesM (M : Machine n k) (c c' : Cfg n k) : Prop := ∃ m, steps M m (some c) = some c'

theorem ReachesM.refl (M : Machine n k) (c : Cfg n k) : ReachesM M c c := ⟨0, rfl⟩

theorem ReachesM.of_step (M : Machine n k) {c c' : Cfg n k} (h : step M c = some c') : ReachesM M c c' :=
  ⟨1, by rw [steps_succ, steps_zero, Option.some_bind, h]⟩

theorem ReachesM.of_steps (M : Machine n k) {c c' : Cfg n k} {m : ℕ} (h : steps M m (some c) = some c') :
    ReachesM M c c' := ⟨m, h⟩

theorem ReachesM.trans (M : Machine n k) {a b c : Cfg n k} (h1 : ReachesM M a b) (h2 : ReachesM M b c) :
    ReachesM M a c := by
  obtain ⟨m1, h1⟩ := h1
  obtain ⟨m2, h2⟩ := h2
  exact ⟨m2 + m1, by rw [steps_add, h1, h2]⟩

theorem ReachesM.cast (M : Machine n k) {a b b' : Cfg n k} (h : ReachesM M a b) (e : b = b') : ReachesM M a b' :=
  e ▸ h

/-! ### List helpers -/

omit [Inhabited (Fin k)] in
theorem count_set_of_eq (l : List (Fin k)) (j : ℕ) (P x : Fin k) (hj : j < l.length)
    (h : l[j] = P) (hne : x ≠ P) : (l.set j x).count P + 1 = l.count P := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero =>
      simp at h; subst h
      simp [List.count_cons, hne]
    | succ j =>
      simp at hj h
      simp only [List.set_cons_succ, List.count_cons]
      have := ih j hj h
      omega

theorem map_set_self (l : List (Fin k)) (j : ℕ) (x : Fin k) (f : Fin k → Fin k) (hj : j < l.length)
    (h : f x = f l[j]) : (l.set j x).map f = l.map f := by
  rw [List.map_set]
  apply set_of_getD_eq (l.map f) j default (f x) _ (by simpa using hj)
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, h]

theorem IsBlock.append_nonblank {l : List (Fin k)} (hl : IsBlock l) (h0 : 0 < l.length) (t : List (Fin k))
    (ht : ∀ x ∈ t, x ≠ default) : IsBlock (l ++ t) := by
  refine ⟨?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h0, ← List.getD_eq_getElem _ default]
    exact hl.head
  · intro j hj0 hjl
    rw [List.length_append] at hjl
    by_cases hjL : j < l.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hjL, ← List.getD_eq_getElem _ default]
      exact hl.body j hj0 hjL
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (not_lt.mp hjL)]
      exact ht _ (List.getElem_mem _)

/-- `mapRange f l 1 len` is `l.map f` when the leading cell is blank and `f` fixes blanks. -/
theorem mapRange_one_eq_map (f : Fin k → Fin k) (l : List (Fin k)) (h0 : l.getD 0 default = default)
    (hf : f default = default) (hl : 0 < l.length) : mapRange f l 1 l.length = l.map f := by
  rcases l with _ | ⟨a, t⟩
  · simp at hl
  · simp at h0; subst h0
    simp [mapRange, hf]

/-! ### The append chain -/

/-- From the end blank in state `a j`, the chain `a j, …, a (kk-1)` appends `kk − j` cells of `Q`
and ends in `home` two cells left of the new end blank. -/
theorem chain_run (M : Machine n k) (Q : Fin k) (home : Fin n) (a : ℕ → Fin n) (kk : ℕ) :
    ∀ d j, j + d = kk → 0 < d →
      (∀ i, j ≤ i → i + 1 < kk → IsSkipR M (a i) (a (i + 1)) Q Dir.right) →
      IsSkipR M (a (kk - 1)) home Q Dir.left →
      ∀ b : List (Fin k), 0 < b.length →
        ReachesM M ⟨a j, tapeAt b b.length⟩
          ⟨home, tapeAt (b ++ List.replicate d Q) (b.length + d - 2)⟩ := by
  intro d
  induction d with
  | zero => intro j _ hd; omega
  | succ d ih =>
    intro j hjd _ hmid hlast b hb
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hj' : j = kk - 1 := by omega
      subst hj'
      refine (ReachesM.of_step M (skipR_act M _ _ _ _ hlast b hb)).cast M ?_
      have e1 : b ++ [Q] = b ++ List.replicate 1 Q := by simp
      have e2 : b.length - 1 = b.length + 1 - 2 := by omega
      simp only [e1, e2]
    · have h1 : ReachesM M ⟨a j, tapeAt b b.length⟩ ⟨a (j + 1), tapeAt (b ++ [Q]) (b ++ [Q]).length⟩ := by
        refine (ReachesM.of_step M (skipR_act M _ _ _ _ (hmid j (le_refl _) (by omega)) b hb)).cast M ?_
        simp
      have h2 := ih (j + 1) (by omega) hd (fun i hi hi' => hmid i (by omega) hi') hlast (b ++ [Q]) (by simp)
      refine (h1.trans M h2).cast M ?_
      congr 2
      · rw [List.append_assoc, List.singleton_append, List.replicate_succ]
      · simp only [List.length_append, List.length_singleton]; omega

/-! ### copy -/

theorem copy_run (M : Machine n k) (P Q Mk : Fin k) (hP : P ≠ default) (hQ : Q ≠ default) (hM : Mk ≠ default)
    (hPQ : P ≠ Q) (hPM : P ≠ Mk) (hQM : Q ≠ Mk)
    (find home unmark nxt : Fin n) (a : ℕ → Fin n) (kk : ℕ) (hkk : 0 < kk)
    (hfind : IsScan M find P Mk Dir.right (a 0) default Dir.left unmark)
    (hchain : ∀ i, i + 1 < kk → IsSkipR M (a i) (a (i + 1)) Q Dir.right)
    (hlast : IsSkipR M (a (kk - 1)) home Q Dir.left)
    (hhome : IsHome M home find)
    (hunmark : IsSweepL M unmark nxt (fun s => if s = Mk then P else s)) :
    ∀ c (b : List (Fin k)), IsBlock b → b.count P = c → 1 < b.length →
      ReachesM M ⟨find, tapeAt b 1⟩
        ⟨nxt, tapeAt (b.map (fun s => if s = Mk then P else s) ++ List.replicate (kk * c) Q) 1⟩ := by
  set f : Fin k → Fin k := fun s => if s = Mk then P else s with hf
  have hf0 : f default = default := by simp [hf, Ne.symm hM]
  have hfQ : f Q = Q := by simp [hf, hQM]
  have hfP : f P = P := by simp [hf, hPM]
  have hfM : f Mk = P := by simp [hf]
  intro c
  induction c with
  | zero =>
    intro b hb hcount hlen
    have hnoP : ∀ t, 1 ≤ t → t < 1 + (b.length - 1) → b.getD t default ≠ P := by
      intro t _ ht hP'
      have : P ∈ b := by
        rw [← hP', List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      rw [List.count_eq_zero] at hcount
      exact hcount this
    have h1 := scan_skip M hfind b hb (b.length - 1) 1 (le_refl _) (by omega) hnoP
    have h2 := scan_end M hfind b (by omega)
    have h3 := sweepL_run M hunmark (b.length - 1) b hb (by omega)
    rw [show 1 + (b.length - 1) = b.length from by omega] at h1
    simp only [List.length_append, List.length_singleton] at h2
    rw [tapeAt_append_default b _ (by omega)] at h2
    refine ((ReachesM.of_steps M h1).trans M ((ReachesM.of_step M h2).trans M (ReachesM.of_steps M h3))).cast M ?_
    rw [show b.length - 1 + 1 = b.length from by omega, mapRange_one_eq_map f b hb.head hf0 (by omega)]
    simp
  | succ c ih =>
    intro b hb hcount hlen
    classical
    -- the first P
    have hex : ∃ j, j < b.length ∧ b.getD j default = P := by
      have : P ∈ b := List.count_pos_iff.mp (by omega)
      obtain ⟨j, hj, hjP⟩ := List.getElem_of_mem this
      exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]; exact hjP⟩
    set j := Nat.find hex with hj
    have hjspec : j < b.length ∧ b.getD j default = P := Nat.find_spec hex
    have hjmin : ∀ t, t < j → ¬ (t < b.length ∧ b.getD t default = P) := fun t ht => Nat.find_min hex ht
    have hj1 : 1 ≤ j := by
      by_contra h; push_neg at h
      have h0 : j = 0 := by omega
      have := hjspec.2
      rw [h0, hb.head] at this
      exact hP this.symm
    -- find: skip to j, mark it, land on j + 1 in a 0
    have h1 := scan_skip M hfind b hb (j - 1) 1 (le_refl _) (by omega)
      (fun t h1 h2 hP' => hjmin t (by omega) ⟨by omega, hP'⟩)
    rw [show 1 + (j - 1) = j from by omega] at h1
    have h2 := scan_found M hfind b j hjspec.1 hjspec.2 (by omega)
    set b1 := b.set j Mk with hb1
    have hb1len : b1.length = b.length := List.length_set _ _ _
    have hb1blk : IsBlock b1 := hb.set j Mk (by omega) hjspec.1 hM
    -- a 0: skip right to the end blank
    have ha0 : ∃ nx d, IsSkipR M (a 0) nx Q d := by
      rcases Nat.lt_or_ge 1 kk with h | h
      · exact ⟨a 1, Dir.right, hchain 0 (by omega)⟩
      · have : kk = 1 := by omega
        exact ⟨home, Dir.left, by rw [show (0 : ℕ) = kk - 1 from by omega]; exact hlast⟩
    obtain ⟨nx, d, ha0⟩ := ha0
    have h3 := skipR_run M _ _ _ _ ha0 b1 hb1blk (b1.length - (j + 1)) (j + 1) (by omega) (by omega)
    -- the chain appends kk Q's and ends in home
    have h4 := chain_run M Q home a kk kk 0 (by omega) hkk (fun i _ hi => hchain i hi) hlast b1 (by omega)
    set b2 := b1 ++ List.replicate kk Q with hb2
    have hb2len : b2.length = b.length + kk := by simp [hb2, hb1len]
    have hb2blk : IsBlock b2 := hb1blk.append_nonblank (by omega) _ (by
      intro x hx; rw [List.eq_of_mem_replicate hx]; exact hQ)
    -- home: back to index 1 in find
    have h5 := home_run M home find hhome b2 hb2blk (b1.length + kk - 2) (by omega) (by omega)
    -- induction hypothesis on b2
    have hcount2 : b2.count P = c := by
      have := count_set_of_eq b j P Mk hjspec.1 (by rw [← List.getD_eq_getElem _ default]; exact hjspec.2) (Ne.symm hPM)
      have hcr : (List.replicate kk Q).count P = 0 :=
        List.count_eq_zero.mpr (fun h => hPQ (List.eq_of_mem_replicate h))
      rw [hb2, List.count_append, hcr, hb1]
      omega
    have h6 := ih b2 hb2blk hcount2 (by omega)
    -- assemble
    have hchainR : ReachesM M ⟨find, tapeAt b 1⟩ ⟨find, tapeAt b2 1⟩ := by
      refine (ReachesM.of_steps M h1).trans M ((ReachesM.of_step M h2).trans M ?_)
      refine (ReachesM.of_steps M h3).trans M ?_
      refine ((ReachesM.cast M h4 ?_).trans M (ReachesM.of_steps M h5))
      rfl
    have hlist : b2.map f ++ List.replicate (kk * c) Q = b.map f ++ List.replicate (kk * (c + 1)) Q := by
      rw [hb2, List.map_append, map_set_self b j Mk f hjspec.1 (by
        rw [hfM, ← List.getD_eq_getElem _ default, hjspec.2, hfP]),
        List.map_replicate, hfQ, List.append_assoc, ← List.replicate_add,
        show kk + kk * c = kk * (c + 1) from by ring]
    refine (hchainR.trans M h6).cast M ?_
    rw [hlist]

end Multi
