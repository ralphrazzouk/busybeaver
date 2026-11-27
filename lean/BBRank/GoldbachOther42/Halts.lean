import BBRank.GoldbachOther42.Search
import BBRank.Core.Framework
import BBRank.Core.Determinism

/-!
# The 42-state machine halts iff there is a third exception to Goldbach's other conjecture

Goldbach's other conjecture says every odd composite number is a prime plus twice a square. It fails at 5777 and 5993 (Stern 1856), and it is open whether these are the only exceptions. Allowing the square to be zero makes the primes representable too, so the exceptions are exactly the odd `n ≥ 3` that are not a prime plus twice a square. The machine enumerates the odd `n ≥ 3`, counts the exceptions in a unary block, and halts at the third one. Positive progress between candidates prevents any unaccounted halt.
-/

namespace BBRank.GoldbachOther42

open Turing Multi
open M42 (machine)

/-- `n` is a prime plus twice a square (the square may be zero). -/
def Rep (n : ℕ) : Prop := ∃ a p, Nat.Prime p ∧ n = p + 2 * a ^ 2

/-- An exception: an odd `n ≥ 3` that is not a prime plus twice a square. -/
def Exception (n : ℕ) : Prop := Odd n ∧ 3 ≤ n ∧ ¬ Rep n

/-- The refined conjecture: 5777 and 5993 are the only exceptions. -/
def OnlyTwoExceptions : Prop := ∀ n, Exception n → n = 5777 ∨ n = 5993

theorem rep_iff (n : ℕ) : Rep n ↔ ∃ b, 2 * b ^ 2 < n ∧ Nat.Prime (n - 2 * b ^ 2) := by
  constructor
  · rintro ⟨a, p, hp, rfl⟩
    exact ⟨a, by have := hp.two_le; omega, by rwa [Nat.add_sub_cancel]⟩
  · rintro ⟨b, hb, hp⟩
    exact ⟨b, _, hp, by omega⟩

/-! ## Boot -/

private def bootTape : List Bit := zeros 12 ++ [1, 1, 1, 0, 0, 1] ++ zeros 6

theorem boot_list :
    Multi.Framework.lrun machine 16 (some (0, zeros 24, 12)) = some (0, bootTape, 12) := by decide!

theorem boot_steps :
    steps machine 16 (some (Multi.init (by decide : 0 < 42))) = some (testCfg 0 3 0 1) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 42) = ⟨0, tapeAt (zeros 24) 12⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 42 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 12 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 16 0 (zeros 24) 12 0 bootTape 12 boot_list]
  congr 1
  change cfg 0 (zeros 12) (1 :: 1 :: 1 :: 0 :: 0 :: 1 :: zeros 6) = testCfg 0 3 0 1
  rw [show (zeros 12 : List Bit) = [0] ++ zeros 11 from rfl, cfg_zeros_left,
    show (1 :: 1 :: 1 :: 0 :: 0 :: 1 :: zeros 6 : List Bit) = [1, 1, 1, 0, 0, 1] ++ zeros 6 from rfl, cfg_zeros]
  rfl

/-! ## Distinct entries -/

theorem getI_ones (q r : ℕ) (X : List Bit) : (List.replicate (q + 1 + r) (1 : Bit) ++ X).getI q = 1 := by
  induction q with
  | zero => rw [show 0 + 1 + r = r + 1 by omega]; rfl
  | succ q ih =>
    rw [show q + 1 + 1 + r = (q + 1 + r) + 1 by omega, List.replicate_succ, List.cons_append, List.getI_cons_succ]
    exact ih

theorem getI_zero_after (q : ℕ) (X : List Bit) : (List.replicate q (1 : Bit) ++ 0 :: X).getI q = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [List.replicate_succ, List.cons_append, List.getI_cons_succ]; exact ih

/-- Successive entries differ at the cell just right of the old candidate block, so a round takes at least one step. -/
theorem testCfg_ne (c c' p : ℕ) (hp : 1 ≤ p) : testCfg c p 0 1 ≠ testCfg c' (p + 2) 0 1 := by
  intro h
  have h' := congrArg (fun C : Multi.Cfg 42 2 => C.Tape.right.nth (p - 1)) h
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [testCfg, cfg, Tape.mk₂, Tape.mk', ListBlank.tail_mk, ListBlank.nth_mk,
    Nat.add_sub_cancel] at h'
  have hl : (ones (q + 1) ++ 0 :: (ones 0 ++ 0 :: ones 1) : List Bit).tail.getI q = 0 := by
    show (List.replicate q (1 : Bit) ++ 0 :: (ones 0 ++ 0 :: ones 1)).getI q = 0
    exact getI_zero_after q _
  have hr : (ones (q + 1 + 2) ++ 0 :: (ones 0 ++ 0 :: ones 1) : List Bit).tail.getI q = 1 := by
    show (List.replicate (q + 1 + 1) (1 : Bit) ++ 0 :: (ones 0 ++ 0 :: ones 1)).getI q = 1
    exact getI_ones q 1 _
  rw [hl, hr] at h'
  exact absurd h' (by decide)

/-! ## Counting the exceptions -/

section Counting

open Classical

/-- The number of exceptions below `N`. -/
noncomputable def cnt (N : ℕ) : ℕ := Nat.count Exception N

theorem exception_iff (n : ℕ) (hodd : Odd n) (h3 : 3 ≤ n) : Exception n ↔ ¬ Rep n := by
  unfold Exception
  tauto

theorem cnt_three : cnt 3 = 0 := by
  unfold cnt
  simp [Nat.count_succ, Exception]

theorem cnt_next (i : ℕ) : cnt (2 * (i + 1) + 3) = cnt (2 * i + 3) + if Exception (2 * i + 3) then 1 else 0 := by
  unfold cnt
  have heven : ¬ Exception (2 * i + 3 + 1) := by
    rintro ⟨⟨u, hu⟩, -, -⟩
    omega
  rw [show 2 * (i + 1) + 3 = 2 * i + 3 + 1 + 1 by omega, Nat.count_succ, Nat.count_succ, if_neg heven]
  rfl

theorem cnt_mono {a b : ℕ} (h : a ≤ b) : cnt a ≤ cnt b := Nat.count_monotone _ h

/-- From one entry to the next, counting the current candidate if it is an exception. -/
theorem next_entry (i : ℕ) (h : cnt (2 * (i + 1) + 3) ≤ 2) :
    ∃ m, 1 ≤ m ∧ steps machine m (some (testCfg (cnt (2 * i + 3)) (2 * i + 3) 0 1)) =
      some (testCfg (cnt (2 * (i + 1) + 3)) (2 * (i + 1) + 3) 0 1) := by
  have hodd : Odd (2 * i + 3) := ⟨i + 1, by omega⟩
  have hgo : Goes (testCfg (cnt (2 * i + 3)) (2 * i + 3) 0 1)
      (testCfg (cnt (2 * (i + 1) + 3)) (2 * (i + 1) + 3) 0 1) := by
    rw [cnt_next, show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by omega]
    have hstart : testCfg (cnt (2 * i + 3)) (2 * i + 3) 0 1 =
        testCfg (cnt (2 * i + 3)) (2 * i + 3) (2 * 0 ^ 2) (2 * 0 + 1) := by simp
    rw [hstart]
    by_cases hE : Exception (2 * i + 3)
    · rw [if_pos hE]
      have hnr := (exception_iff _ hodd (by omega)).mp hE
      have hc : cnt (2 * i + 3) ≤ 1 := by
        have := cnt_next i
        rw [if_pos hE] at this
        omega
      exact round_bad (2 * i + 3) _ hodd hc (2 * i + 3) 0 (by simp) (by omega)
        (fun b _ hb hp => hnr ((rep_iff _).mpr ⟨b, hb, hp⟩))
    · rw [if_neg hE, Nat.add_zero]
      have hr : Rep (2 * i + 3) := by
        by_contra hr
        exact hE ((exception_iff _ hodd (by omega)).mpr hr)
      obtain ⟨b, hb, hp⟩ := (rep_iff _).mp hr
      exact round_good (2 * i + 3) _ (2 * i + 3) 0 (by simp) ⟨b, Nat.zero_le _, hb, hp⟩
  obtain ⟨m, hm⟩ := hgo
  refine ⟨m, ?_, hm⟩
  by_contra h0
  have hm0 : m = 0 := by omega
  rw [hm0, steps_zero] at hm
  exact testCfg_ne _ _ (2 * i + 3) (by omega)
    (by rw [show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by omega] at hm; exact Option.some.inj hm)

/-- Every entry before the third exception is reached after at least its index in machine transitions. -/
theorem reaches_entry (i : ℕ) (h : cnt (2 * i + 3) ≤ 2) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 42))) =
      some (testCfg (cnt (2 * i + 3)) (2 * i + 3) 0 1) := by
  induction i with
  | zero => exact ⟨16, by omega, by rw [Nat.mul_zero, Nat.zero_add, cnt_three]; exact boot_steps⟩
  | succ i ih =>
    obtain ⟨m, hm, hrun⟩ := ih (le_trans (cnt_mono (by omega)) h)
    obtain ⟨k, hk, hnext⟩ := next_entry i h
    exact ⟨k + m, by omega, by rw [steps_add, hrun, hnext]⟩

/-- On reaching the third exception, the machine halts. -/
theorem halts_at (i : ℕ) (hc : cnt (2 * i + 3) = 2) (hE : Exception (2 * i + 3)) :
    Multi.Halts machine (by decide : 0 < 42) := by
  obtain ⟨m, -, hm⟩ := reaches_entry i (by omega)
  rw [hc] at hm
  have hodd : Odd (2 * i + 3) := ⟨i + 1, by omega⟩
  have hnr := (exception_iff _ hodd (by omega)).mp hE
  obtain ⟨C, ⟨k, hk⟩, hstop⟩ := round_halt (2 * i + 3) hodd (2 * i + 3) 0 (by simp) (by omega)
    (fun b _ hb hp => hnr ((rep_iff _).mpr ⟨b, hb, hp⟩))
  refine ⟨1 + k + m, ?_⟩
  rw [nth_cfg_eq_steps, steps_add, steps_add, hm, show testCfg 2 (2 * i + 3) 0 1 =
    testCfg 2 (2 * i + 3) (2 * 0 ^ 2) (2 * 0 + 1) by simp, hk, steps_succ, steps_zero, Option.some_bind, hstop]

theorem halts_iff_three :
    Multi.Halts machine (by decide : 0 < 42) ↔ ∃ N, 3 ≤ cnt N := by
  classical
  constructor
  · rintro ⟨N, hN⟩
    rw [nth_cfg_eq_steps] at hN
    by_contra hno
    push_neg at hno
    obtain ⟨m, hNm, hm⟩ := reaches_entry (N + 1) (by have := hno (2 * (N + 1) + 3); omega)
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hm] at hbad
    contradiction
  · intro hex
    let N := Nat.find hex
    have hN : 3 ≤ cnt N := Nat.find_spec hex
    have hmin : ∀ M < N, cnt M < 3 := fun M hM => by have := Nat.find_min hex hM; omega
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by
      have : N ≠ 0 := by intro h0; rw [h0] at hN; simp [cnt] at hN
      omega⟩
    have hstep : cnt (M + 1) = cnt M + if Exception M then 1 else 0 := by
      unfold cnt; rw [Nat.count_succ]
    have hlt := hmin M (by omega)
    rw [← hM] at hstep
    have hE : Exception M := by
      by_contra hE
      rw [if_neg hE] at hstep
      omega
    rw [if_pos hE] at hstep
    obtain ⟨u, hu⟩ := hE.1
    have h3 := hE.2.1
    obtain ⟨i, rfl⟩ : ∃ i, M = 2 * i + 3 := ⟨u - 1, by omega⟩
    exact halts_at i (by omega) hE

/-! ## The two known exceptions -/

theorem exception_5777 : Exception 5777 := by
  refine ⟨⟨2888, by norm_num⟩, by norm_num, ?_⟩
  rintro ⟨a, p, hp, h⟩
  have ha : a ≤ 53 := by nlinarith
  have hp2 : Nat.Prime (5777 - 2 * a ^ 2) := by rwa [show 5777 - 2 * a ^ 2 = p by omega]
  interval_cases a <;> norm_num at hp2

theorem exception_5993 : Exception 5993 := by
  refine ⟨⟨2996, by norm_num⟩, by norm_num, ?_⟩
  rintro ⟨a, p, hp, h⟩
  have ha : a ≤ 54 := by nlinarith
  have hp2 : Nat.Prime (5993 - 2 * a ^ 2) := by rwa [show 5993 - 2 * a ^ 2 = p by omega]
  interval_cases a <;> norm_num at hp2

theorem three_iff_other : (∃ N, 3 ≤ cnt N) ↔ ∃ n, Exception n ∧ n ≠ 5777 ∧ n ≠ 5993 := by
  constructor
  · rintro ⟨N, hN⟩
    unfold cnt at hN
    rw [Nat.count_eq_card_filter_range] at hN
    change 3 ≤ ((Finset.range N).filter Exception).card at hN
    by_contra hno
    push_neg at hno
    have hsub : (Finset.range N).filter Exception ⊆ {5777, 5993} := by
      intro n hn
      rw [Finset.mem_filter] at hn
      by_cases h1 : n = 5777
      · simp [h1]
      · simp [hno n hn.2 h1]
    have := Finset.card_le_card hsub
    have h2 : ({5777, 5993} : Finset ℕ).card = 2 := by decide
    omega
  · rintro ⟨n, hn, h1, h2⟩
    refine ⟨max n 5993 + 1, ?_⟩
    unfold cnt
    rw [Nat.count_eq_card_filter_range]
    change 3 ≤ ((Finset.range (max n 5993 + 1)).filter Exception).card
    have hsub : ({5777, 5993, n} : Finset ℕ) ⊆ (Finset.range (max n 5993 + 1)).filter Exception := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hx with rfl | rfl | rfl
      · exact ⟨by omega, exception_5777⟩
      · exact ⟨by omega, exception_5993⟩
      · exact ⟨by omega, hn⟩
    have h3 : ({5777, 5993, n} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_not_mem (by simp; omega), Finset.card_insert_of_not_mem (by simp; omega),
        Finset.card_singleton]
    have := Finset.card_le_card hsub
    omega

end Counting

/-- Full verification of the actual 42-state two-symbol table: it halts iff some odd `n ≥ 3` other than 5777 and 5993 is not a prime plus twice a square. No minimality is claimed. -/
theorem halts_iff_third_exception :
    Multi.Halts M42.machine (by decide : 0 < 42) ↔ ∃ n, Exception n ∧ n ≠ 5777 ∧ n ≠ 5993 :=
  halts_iff_three.trans three_iff_other

theorem halts_iff_not_onlyTwoExceptions :
    Multi.Halts M42.machine (by decide : 0 < 42) ↔ ¬ OnlyTwoExceptions := by
  rw [halts_iff_third_exception]
  unfold OnlyTwoExceptions
  push_neg
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    exact ⟨n, hn, h1, h2⟩
  · rintro ⟨n, hn, h1, h2⟩
    exact ⟨n, hn, h1, h2⟩

end BBRank.GoldbachOther42
