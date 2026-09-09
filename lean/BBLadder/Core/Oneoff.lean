import BBLadder.Core.Sub

/-!
# One-off macro compositions

* `kill_run`: sweep right turning the listed symbols into `X`, then home.
* `append_run`: from home, append `k` constant cells, then home.
* `zero_test_run`: from home, is there a `Q` cell? Found: home, `nonzero`. None: `zero` on the last cell.
* `hitchain_run`: the hit counter: from the last cell, count `H` cells; fewer than two: append one
  `H` and continue home; two or more: halt.
-/

namespace Multi

variable {n k : ℕ} [Inhabited (Fin k)]

open Turing

/-- The machine halts from `c` in finitely many steps. -/
def HaltsFrom (M : Machine n k) (c : Cfg n k) : Prop := ∃ m, steps M m (some c) = none

theorem HaltsFrom.of_reaches (M : Machine n k) {c c' : Cfg n k} (h1 : ReachesM M c c') (h2 : HaltsFrom M c') :
    HaltsFrom M c := by
  obtain ⟨m1, h1⟩ := h1
  obtain ⟨m2, h2⟩ := h2
  exact ⟨m2 + m1, by rw [steps_add, h1, h2]⟩

theorem HaltsFrom.of_step_none (M : Machine n k) {c : Cfg n k} (h : step M c = none) : HaltsFrom M c :=
  ⟨1, by rw [steps_succ, steps_zero, Option.some_bind, h]⟩

/-- Skipping needs only the skip rows. -/
theorem scan_skip' (M : Machine n k) (q : Fin n) (P : Fin k)
    (hskip : ∀ s, s ≠ default → s ≠ P → M q s = some (q, ⟨Dir.right, s⟩)) (l : List (Fin k)) (hl : IsBlock l) :
    ∀ m i, 1 ≤ i → i + m ≤ l.length → (∀ t, i ≤ t → t < i + m → l.getD t default ≠ P) →
      steps M m (some ⟨q, tapeAt l i⟩) = some ⟨q, tapeAt l (i + m)⟩ := by
  intro m
  induction m with
  | zero => intro i _ _ _; rfl
  | succ m ih =>
    intro i hi hlen hnoP
    have hlt : i < l.length := by omega
    have hs : l.getD i default ≠ default := hl.body i hi hlt
    have hnP : l.getD i default ≠ P := hnoP i (le_refl _) (by omega)
    have hstep : step M ⟨q, tapeAt l i⟩ = some ⟨q, tapeAt l (i + 1)⟩ := by
      rw [step_tapeAt M q q l i hlt (l.getD i default) Dir.right (hskip _ hs hnP)]
      rw [write_tapeAt l i _ hlt, set_getD_self l i default hlt, move_right_tapeAt l i hlt]
    rw [steps_succ]
    simp only [Option.some_bind, hstep]
    rw [show i + (m + 1) = (i + 1) + m from by omega]
    exact ih (i + 1) (by omega) (by omega) (fun t h1 h2 => hnoP t (by omega) (by omega))

/-- A home state entered on the leading blank steps right. -/
theorem home_zero (M : Machine n k) (q nxt : Fin n) (hq : IsHome M q nxt) (l : List (Fin k)) (hl : IsBlock l)
    (hlen : 0 < l.length) : step M ⟨q, tapeAt l 0⟩ = some ⟨nxt, tapeAt l 1⟩ := by
  rw [step_tapeAt M q nxt l 0 hlen default Dir.right (by rw [hl.head]; exact hq.1)]
  rw [write_tapeAt l 0 _ hlen, set_of_getD_eq l 0 default default hl.head hlen, move_right_tapeAt l 0 hlen]

/-- From any block index (including 0 and the end blank is excluded) a home state reaches home. -/
theorem home_any (M : Machine n k) (q nxt : Fin n) (hq : IsHome M q nxt) (l : List (Fin k)) (hl : IsBlock l)
    (i : ℕ) (hi : i < l.length) : ReachesM M ⟨q, tapeAt l i⟩ ⟨nxt, tapeAt l 1⟩ := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact ReachesM.of_step M (home_zero M q nxt hq l hl (by omega))
  · exact ReachesM.of_steps M (home_run M q nxt hq l hl i hpos hi)

/-! ### kill -/

theorem kill_run (M : Machine n k) (sweep home nxt : Fin n) (f : Fin k → Fin k)
    (hs : IsSweepR M sweep home f) (hh : IsHome M home nxt) (hf0 : f default = default)
    (b : List (Fin k)) (hb : IsBlock b) (hlen : 1 < b.length) :
    ReachesM M ⟨sweep, tapeAt b 1⟩ ⟨nxt, tapeAt (b.map f) 1⟩ := by
  have h1 := sweepR_run M hs (b.length - 1) b 1 hb (le_refl _) (by omega)
  have h2 := sweepR_end M hs (mapRange f b 1 b.length) (by rw [mapRange_length _ _ _ _ (by omega) (le_refl _)]; omega)
  rw [mapRange_length _ _ _ _ (by omega) (le_refl _)] at h2
  have hb' : IsBlock (b.map f) := by
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ← List.getD_eq_getElem _ default, hb.head, hf0]
    · intro j hj0 hjl
      rw [List.length_map] at hjl
      rw [List.getD_eq_getElem _ _ (by simp; exact hjl), List.getElem_map, ← List.getD_eq_getElem _ default]
      exact hs.keeps _ (hb.body j hj0 hjl)
  rw [mapRange_one_eq_map f b hb.head hf0 (by omega)] at h1 h2
  have h3 := home_any M home nxt hh (b.map f) hb' (b.length - 1) (by simp; omega)
  exact ((ReachesM.of_steps M h1).trans M (ReachesM.of_step M h2)).trans M h3

/-! ### constant append -/

theorem append_run (M : Machine n k) (Q : Fin k) (home nxt : Fin n) (a : ℕ → Fin n) (kk : ℕ) (hkk : 0 < kk)
    (hchain : ∀ i, i + 1 < kk → IsSkipR M (a i) (a (i + 1)) Q Dir.right)
    (hlast : IsSkipR M (a (kk - 1)) home Q Dir.left) (hh : IsHome M home nxt) (hQ : Q ≠ default)
    (b : List (Fin k)) (hb : IsBlock b) (hlen : 1 < b.length) :
    ReachesM M ⟨a 0, tapeAt b 1⟩ ⟨nxt, tapeAt (b ++ List.replicate kk Q) 1⟩ := by
  have ha0 : ∃ nx d, IsSkipR M (a 0) nx Q d := by
    rcases Nat.lt_or_ge 1 kk with h | h
    · exact ⟨a 1, Dir.right, hchain 0 (by omega)⟩
    · exact ⟨home, Dir.left, by rw [show (0 : ℕ) = kk - 1 from by omega]; exact hlast⟩
  obtain ⟨nx, d, ha0⟩ := ha0
  have h1 := skipR_run M _ _ _ _ ha0 b hb (b.length - 1) 1 (by omega) (le_refl _)
  have h2 := chain_run M Q home a kk kk 0 (by omega) hkk (fun i _ hi => hchain i hi) hlast b (by omega)
  have hb' : IsBlock (b ++ List.replicate kk Q) :=
    hb.append_nonblank (by omega) _ (by intro x hx; rw [List.eq_of_mem_replicate hx]; exact hQ)
  have h3 := home_any M home nxt hh _ hb' (b.length + kk - 2) (by simp; omega)
  exact ((ReachesM.of_steps M h1).trans M h2).trans M h3

/-! ### zero test -/

theorem zero_test_run (M : Machine n k) (Q : Fin k) (hQ : Q ≠ default) (scan home nonzero zero : Fin n)
    (hs : IsScan M scan Q Q Dir.left home default Dir.left zero) (hh : IsHome M home nonzero)
    (b : List (Fin k)) (hb : IsBlock b) (hlen : 1 < b.length) :
    (0 < b.count Q → ReachesM M ⟨scan, tapeAt b 1⟩ ⟨nonzero, tapeAt b 1⟩) ∧
    (b.count Q = 0 → ReachesM M ⟨scan, tapeAt b 1⟩ ⟨zero, tapeAt b (b.length - 1)⟩) := by
  classical
  constructor
  · intro hpos
    have hex : ∃ j, j < b.length ∧ b.getD j default = Q := by
      have : Q ∈ b := List.count_pos_iff.mp hpos
      obtain ⟨j, hj, hjQ⟩ := List.getElem_of_mem this
      exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]; exact hjQ⟩
    set j := Nat.find hex with hj
    have hjspec : j < b.length ∧ b.getD j default = Q := Nat.find_spec hex
    have hjmin : ∀ t, t < j → ¬ (t < b.length ∧ b.getD t default = Q) := fun t ht => Nat.find_min hex ht
    have hj1 : 1 ≤ j := by
      by_contra h; push_neg at h
      have h0 : j = 0 := by omega
      have := hjspec.2
      rw [h0, hb.head] at this
      exact hQ this.symm
    have h1 := scan_skip M hs b hb (j - 1) 1 (le_refl _) (by omega)
      (fun t h1 h2 hQ' => hjmin t (by omega) ⟨by omega, hQ'⟩)
    rw [show 1 + (j - 1) = j from by omega] at h1
    have h2 := scan_found M hs b j hjspec.1 hjspec.2 (by omega)
    have hset : b.set j Q = b := set_of_getD_eq b j default Q hjspec.2 hjspec.1
    rw [hset] at h2
    have h3 := home_any M home nonzero hh b hb (j - 1) (by omega)
    exact ((ReachesM.of_steps M h1).trans M (ReachesM.of_step M h2)).trans M h3
  · intro hzero
    have hnoQ : ∀ t, 1 ≤ t → t < 1 + (b.length - 1) → b.getD t default ≠ Q := by
      intro t _ ht hQ'
      have : Q ∈ b := by
        rw [← hQ', List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      rw [List.count_eq_zero] at hzero
      exact hzero this
    have h1 := scan_skip M hs b hb (b.length - 1) 1 (le_refl _) (by omega) hnoQ
    rw [show 1 + (b.length - 1) = b.length from by omega] at h1
    have h2 := scan_end M hs b (by omega)
    simp only [List.length_append, List.length_singleton] at h2
    rw [tapeAt_append_default b _ (by omega)] at h2
    exact (ReachesM.of_steps M h1).trans M (ReachesM.of_step M h2)

/-! ### the hit counter -/

/-- The hit counter. `home0` brings the head home; `c1` scans for `H`: none → append `H`, go left into
`home`; one → `c2`, which scans for a second `H`: none → append `H`; found → halt. -/
theorem hitchain_run (M : Machine n k) (H : Fin k) (hH : H ≠ default) (home0 c1 c2 home nxt : Fin n)
    (h0 : IsHome M home0 c1)
    (h1 : IsScan M c1 H H Dir.right c2 H Dir.left home)
    (h2halt : M c2 H = none) (h2blank : M c2 default = some (home, ⟨Dir.left, H⟩))
    (h2skip : ∀ s, s ≠ default → s ≠ H → M c2 s = some (c2, ⟨Dir.right, s⟩))
    (hh : IsHome M home nxt)
    (b : List (Fin k)) (hb : IsBlock b) (hlen : 1 < b.length) (i : ℕ) (hi : i < b.length) :
    (b.count H ≤ 1 → ReachesM M ⟨home0, tapeAt b i⟩ ⟨nxt, tapeAt (b ++ [H]) 1⟩) ∧
    (2 ≤ b.count H → HaltsFrom M ⟨home0, tapeAt b i⟩) := by
  classical
  have hgo := home_any M home0 c1 h0 b hb i hi
  have hb' : IsBlock (b ++ [H]) := hb.append_nonblank (by omega) _ (by simp [hH])
  -- appending H at the end from state c1 or c2 at the end blank, then home
  have hfin : ∀ q, M q default = some (home, ⟨Dir.left, H⟩) →
      ReachesM M ⟨q, tapeAt b b.length⟩ ⟨nxt, tapeAt (b ++ [H]) 1⟩ := by
    intro q hq
    have hblank : b.getD b.length default = default := by simp
    have hh' : (tapeAt b b.length).head = default := by rw [head_tapeAt, hblank]
    have hstep : step M ⟨q, tapeAt b b.length⟩ = some ⟨home, ((tapeAt b b.length).write H).move Dir.left⟩ := by
      simp only [step, hh', hq, Option.map_some']
    rw [write_tapeAt_end, move_left_tapeAt _ _ (by omega) (by simp)] at hstep
    exact (ReachesM.of_step M hstep).trans M (home_any M home nxt hh _ hb' (b.length - 1) (by simp; omega))
  constructor
  · intro hle
    by_cases h0c : b.count H = 0
    · have hnoH : ∀ t, 1 ≤ t → t < 1 + (b.length - 1) → b.getD t default ≠ H := by
        intro t _ ht hH'
        have : H ∈ b := by rw [← hH', List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rw [List.count_eq_zero] at h0c
        exact h0c this
      have hs := scan_skip M h1 b hb (b.length - 1) 1 (le_refl _) (by omega) hnoH
      rw [show 1 + (b.length - 1) = b.length from by omega] at hs
      exact hgo.trans M ((ReachesM.of_steps M hs).trans M (hfin c1 h1.blank))
    · -- exactly one H at j
      have hex : ∃ j, j < b.length ∧ b.getD j default = H := by
        have : H ∈ b := List.count_pos_iff.mp (by omega)
        obtain ⟨j, hj, hjH⟩ := List.getElem_of_mem this
        exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]; exact hjH⟩
      set j := Nat.find hex with hj
      have hjspec : j < b.length ∧ b.getD j default = H := Nat.find_spec hex
      have hjmin : ∀ t, t < j → ¬ (t < b.length ∧ b.getD t default = H) := fun t ht => Nat.find_min hex ht
      have hj1 : 1 ≤ j := by
        by_contra h; push_neg at h
        have := hjspec.2; rw [show j = 0 from by omega, hb.head] at this; exact hH this.symm
      have hs1 := scan_skip M h1 b hb (j - 1) 1 (le_refl _) (by omega)
        (fun t ht1 ht2 hH' => hjmin t (by omega) ⟨by omega, hH'⟩)
      rw [show 1 + (j - 1) = j from by omega] at hs1
      have hs2 := scan_found M h1 b j hjspec.1 hjspec.2 (by omega)
      rw [set_of_getD_eq b j default H hjspec.2 hjspec.1] at hs2
      -- no second H after j: count H = 1 and b[j] = H
      have hnoH2 : ∀ t, j + 1 ≤ t → t < j + 1 + (b.length - (j + 1)) → b.getD t default ≠ H := by
        intro t ht1 ht2 hH'
        have hcnt : b.count H = 1 := by omega
        have hsplit := count_drop_split H b 1 j hj1 hjspec.1 hjspec.2
          (fun t ht1 ht2 hH'' => hjmin t ht2 ⟨by omega, hH''⟩)
        have hdrop1 : (b.drop 1).count H = b.count H := by
          have : b = b.take 1 ++ b.drop 1 := (List.take_append_drop _ _).symm
          conv_rhs => rw [this, List.count_append]
          have : (b.take 1).count H = 0 := by
            rw [List.count_eq_zero]; intro hm
            obtain ⟨t, ht, hHt⟩ := List.getElem_of_mem hm
            have ht' : t = 0 := by have := ht; rw [List.length_take] at this; omega
            subst ht'
            rw [List.getElem_take, ← List.getD_eq_getElem _ default, hb.head] at hHt
            exact hH hHt.symm
          omega
        have : (b.drop (j + 1)).count H = 0 := by omega
        rw [List.count_eq_zero] at this
        apply this
        have hmem : b[t] = (b.drop (j + 1))[t - (j + 1)]'(by simp; omega) := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← hH', List.getD_eq_getElem _ _ (by omega), hmem]
        exact List.getElem_mem _
      have hs3 := scan_skip' M c2 H h2skip b hb (b.length - (j + 1)) (j + 1) (by omega) (by omega) hnoH2
      rw [show j + 1 + (b.length - (j + 1)) = b.length from by omega] at hs3
      exact hgo.trans M (((ReachesM.of_steps M hs1).trans M (ReachesM.of_step M hs2)).trans M
        ((ReachesM.of_steps M hs3).trans M (hfin c2 h2blank)))
  · intro hge
    -- first H at j, second at j' > j: c2 finds it and halts
    have hex : ∃ j, j < b.length ∧ b.getD j default = H := by
      have : H ∈ b := List.count_pos_iff.mp (by omega)
      obtain ⟨j, hj, hjH⟩ := List.getElem_of_mem this
      exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]; exact hjH⟩
    set j := Nat.find hex with hj
    have hjspec : j < b.length ∧ b.getD j default = H := Nat.find_spec hex
    have hjmin : ∀ t, t < j → ¬ (t < b.length ∧ b.getD t default = H) := fun t ht => Nat.find_min hex ht
    have hj1 : 1 ≤ j := by
      by_contra h; push_neg at h
      have := hjspec.2; rw [show j = 0 from by omega, hb.head] at this; exact hH this.symm
    have hs1 := scan_skip M h1 b hb (j - 1) 1 (le_refl _) (by omega)
      (fun t ht1 ht2 hH' => hjmin t (by omega) ⟨by omega, hH'⟩)
    rw [show 1 + (j - 1) = j from by omega] at hs1
    have hs2 := scan_found M h1 b j hjspec.1 hjspec.2 (by omega)
    rw [set_of_getD_eq b j default H hjspec.2 hjspec.1] at hs2
    -- a second H exists after j
    have hsplit := count_drop_split H b 1 j hj1 hjspec.1 hjspec.2
      (fun t ht1 ht2 hH'' => hjmin t ht2 ⟨by omega, hH''⟩)
    have hdrop1 : (b.drop 1).count H = b.count H := by
      have : b = b.take 1 ++ b.drop 1 := (List.take_append_drop _ _).symm
      conv_rhs => rw [this, List.count_append]
      have : (b.take 1).count H = 0 := by
        rw [List.count_eq_zero]; intro hm
        obtain ⟨t, ht, hHt⟩ := List.getElem_of_mem hm
        have ht' : t = 0 := by have := ht; rw [List.length_take] at this; omega
        subst ht'
        rw [List.getElem_take, ← List.getD_eq_getElem _ default, hb.head] at hHt
        exact hH hHt.symm
      omega
    have hex2 : ∃ q, j + 1 ≤ q ∧ q < b.length ∧ b.getD q default = H := by
      have : H ∈ b.drop (j + 1) := List.count_pos_iff.mp (by omega)
      obtain ⟨t, ht, hHt⟩ := List.getElem_of_mem this
      have ht' : t < b.length - (j + 1) := by simpa using ht
      rw [List.getElem_drop] at hHt
      exact ⟨j + 1 + t, by omega, by omega, by rw [List.getD_eq_getElem _ _ (by omega)]; exact hHt⟩
    set q := Nat.find hex2 with hq
    have hqspec : j + 1 ≤ q ∧ q < b.length ∧ b.getD q default = H := Nat.find_spec hex2
    have hqmin : ∀ t, t < q → ¬ (j + 1 ≤ t ∧ t < b.length ∧ b.getD t default = H) := fun t ht => Nat.find_min hex2 ht
    have hs3 := scan_skip' M c2 H h2skip b hb (q - (j + 1)) (j + 1) (by omega) (by omega)
      (fun t ht1 ht2 hH' => hqmin t (by omega) ⟨ht1, by omega, hH'⟩)
    rw [show j + 1 + (q - (j + 1)) = q from by omega] at hs3
    have hhalt : step M ⟨c2, tapeAt b q⟩ = none := by
      have hh' : (tapeAt b q).head = H := by rw [head_tapeAt, hqspec.2.2]
      simp only [step, hh', h2halt, Option.map_none']
    exact HaltsFrom.of_reaches M (hgo.trans M (((ReachesM.of_steps M hs1).trans M (ReachesM.of_step M hs2)).trans M
      (ReachesM.of_steps M hs3))) (HaltsFrom.of_step_none M hhalt)

end Multi
