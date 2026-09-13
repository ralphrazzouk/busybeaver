import BBRank.Markov65.Inner
import BBRank.Markov65.Arithmetic

/-! Unbounded decreasing-stride search, proved against the literal two-pointer machine. The arithmetic margin is used only to justify pointer separation; all continuation paths are constructed from actual transitions. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)
open Arithmetic (GapHit)

def cleanAdvance (q a g : ℕ) (h : Bit) (L R : List Bit) : Multi.Cfg 65 2 :=
  cfg 6 (0 :: L) (ones q ++ 0 :: (ones a ++ 0 :: (zeros g ++ 1 :: h :: R)))

def Counted (c : Multi.Cfg 65 2) (q a g : ℕ) (h : Bit) (L R : List Bit) : Prop :=
  (h = 0 → Goes c (cleanAdvance q a g 1 L R)) ∧ (h = 1 → HaltsFrom machine c)

def Tested (P : Prop) (c : Multi.Cfg 65 2) (q a g : ℕ) (h : Bit) (L R : List Bit) : Prop :=
  (P ∧ Counted c q a g h L R) ∨ (¬ P ∧ Goes c (cleanAdvance q a g h L R))

theorem Counted.of_reaches {c c' : Multi.Cfg 65 2} {q a g : ℕ} {h : Bit} {L R : List Bit}
    (hc : Goes c c') (ht : Counted c' q a g h L R) : Counted c q a g h L R :=
  ⟨fun hh => hc.trans machine (ht.1 hh), fun hh => HaltsFrom.of_reaches machine hc (ht.2 hh)⟩

theorem Tested.of_reaches {P : Prop} {c c' : Multi.Cfg 65 2} {q a g : ℕ} {h : Bit} {L R : List Bit}
    (hc : Goes c c') (ht : Tested P c' q a g h L R) : Tested P c q a g h L R := by
  rcases ht with ⟨hp, hh⟩ | ⟨hp, hm⟩
  · exact Or.inl ⟨hp, hh.of_reaches hc⟩
  · exact Or.inr ⟨hp, hc.trans machine hm⟩

theorem inner_units_prefix (m : ℕ) : ∀ i d s b a (L R : List Bit),
    Goes (innerCfg i (d + m) s b (a + m) L R)
      (innerCfg (i + m) d s (b + m) a L R) := by
  induction m with
  | zero => intro i d s b a L R; simpa using ReachesM.refl machine (innerCfg i d s b a L R)
  | succ m ih =>
    intro i d s b a L R
    have h := (inner_unit_positive i (d + m) s b (a + m) L R).trans machine
      (ih (i + 1) d s (b + 1) a L R)
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- At an exhausted stride boundary, the machine really counts the hit and restores the positive caller when it does not halt. -/
theorem inner_counted_hit (i s b g : ℕ) (hb : 1 ≤ b) (h : Bit) (L R : List Bit) :
    Counted (innerCfg (i + 2) 0 s b 0 L (zeros g ++ 1 :: h :: R))
      (i + s + 3) (b + 1) g h L R := by
  apply Counted.of_reaches (inner_stride_hit i s b L _)
  constructor
  · intro hh
    subst h
    refine (seek_hit (g + 1) _ _).trans machine ?_
    have hb' : b - 1 + 2 = b + 1 := by omega
    have hc := positive_first_hit (g + 1) (b - 1) i (s + 2) L R
    rw [hb'] at hc
    simpa only [cleanAdvance, show i + (s + 2) + 1 = i + s + 3 by omega,
      List.append_assoc, List.cons_append, List.replicate_succ] using hc
  · intro hh
    subst h
    exact positive_second_hit (g + 1) _ R

/-- A partial stride with too few A cells restores the entire Q/A tape and returns to ordinary ADVANCE. -/
theorem inner_shortfall_run (i d s b a g : ℕ) (ha : a < d) (h : Bit) (L R : List Bit) :
    Goes (innerCfg i d s b a L (zeros g ++ 1 :: h :: R))
      (cleanAdvance (i + d + s + 1) (b + a + 1) g h L R) := by
  have h1 := inner_units_prefix a i (d - a) s b 0 L (zeros g ++ 1 :: h :: R)
  have hd : d - a + a = d := by omega
  simp only [hd, Nat.zero_add] at h1
  have hd' : d - a - 1 + 1 = d - a := by omega
  have h2 := inner_unit_shortfall (i + a) (d - a - 1) s (b + a) L (zeros g ++ 1 :: h :: R)
  rw [hd'] at h2
  have hq : i + a + (d - a - 1) + s + 2 = i + d + s + 1 := by omega
  simpa only [hq, cleanAdvance] using h1.trans machine h2

/-- All later decreasing strides terminate with the correct lower-root answer. This theorem is unbounded in the unary block lengths and in the number of strides. -/
theorem inner_search (d : ℕ) : ∀ s b a g (h : Bit) (L R : List Bit),
    0 < a → 4 * a + 16 ≤ (d + 1) ^ 2 →
    Tested (GapHit (d + 1) a) (innerCfg 0 d s b a L (zeros g ++ 1 :: h :: R))
      (d + s + 1) (b + a + 1) g h L R := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro s b a g h L R ha hm
    have hd : 3 ≤ d := by
      by_contra hn
      have hd' : d ≤ 2 := by omega
      nlinarith
    by_cases hs : a < d
    · refine Or.inr ⟨?_, ?_⟩
      · exact Arithmetic.gap_loop_miss (k := 0) hm (by omega) (by simp) ha
          (by simpa [Arithmetic.stride] using hs)
      · simpa only [Nat.zero_add] using inner_shortfall_run 0 d s b a g hs h L R
    · have hfull := inner_units d 0 s b (a - d) L (zeros g ++ 1 :: h :: R)
      have had : a - d + d = a := by omega
      simp only [had, Nat.zero_add] at hfull
      apply Tested.of_reaches hfull
      by_cases he : a = d
      · subst a
        refine Or.inl ⟨⟨1, by omega, by simp⟩, ?_⟩
        have hh := inner_counted_hit (d - 2) s (b + d) g (by omega) h L R
        have hdi : d - 2 + 2 = d := by omega
        have hq : d - 2 + s + 3 = d + s + 1 := by omega
        simpa only [hdi, hq, Nat.sub_self] using hh
      · have har : 0 < a - d := by omega
        have hdi : d - 2 + 2 = d := by omega
        have harest : a - d - 1 + 1 = a - d := by omega
        have hnext := inner_next_stride (d - 2) s (b + d) (a - d - 1) L (zeros g ++ 1 :: h :: R)
        rw [hdi, harest] at hnext
        apply Tested.of_reaches hnext
        have hm' : 4 * (a - d) + 16 ≤ (d - 2 + 1) ^ 2 := by
          have hsub : a - d + d = a := by omega
          nlinarith only [hm, hsub, hdi]
        have hr := ih (d - 2) (by omega) (s + 2) (b + d) (a - d) g h L R har hm'
        have hp : GapHit (d + 1) a ↔ GapHit (d - 2 + 1) (a - d) := by
          rw [show d + 1 = (d - 2 + 1) + 2 by omega, Arithmetic.gapHit_step]
          simp only [show d - 2 + 1 + 1 = d by omega]
          simp [show a ≠ 0 by omega, show d ≤ a by omega]
        have hq : d - 2 + (s + 2) + 1 = d + s + 1 := by omega
        have hab : b + d + (a - d) + 1 = b + a + 1 := by omega
        simpa only [Tested, ← hp, hq, hab] using hr

end BBRank.Markov65
