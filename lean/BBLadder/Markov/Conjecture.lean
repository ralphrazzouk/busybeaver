import BBLadder.Core.Two

/-!
# The Markov uniqueness conjecture

A *Markov triple* is a solution in positive integers of `x² + y² + z² = 3xyz`.
Frobenius' uniqueness conjecture: every Markov number is the largest element of
exactly one Markov triple `x ≤ y ≤ z`.
-/

/-- `(x, y, z)` is a Markov triple with `x ≤ y ≤ z`, all positive. -/
def MarkovTriple (x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ x * x + y * y + z * z = 3 * x * y * z

instance (x y z : ℕ) : Decidable (MarkovTriple x y z) := by
  unfold MarkovTriple; infer_instance

/-- The pairs `(x, y)` completing `z` to an ordered Markov triple. Finite since `x ≤ y ≤ z`. -/
def markovPairs (z : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (z + 1)) ×ˢ (Finset.range (z + 1))).filter fun p => MarkovTriple p.1 p.2 z

/-- `z` is a Markov number: it is the maximum of some Markov triple. -/
def IsMarkovNumber (z : ℕ) : Prop := ∃ x y, MarkovTriple x y z

/-- The uniqueness conjecture. -/
def MarkovUniqueness : Prop :=
  ∀ z x y x' y', MarkovTriple x y z → MarkovTriple x' y' z → x = x' ∧ y = y'

/-- Uniqueness fails at `z` iff `z` is the maximum of two distinct ordered triples. -/
def CounterexampleAt (z : ℕ) : Prop := 2 ≤ (markovPairs z).card

theorem markovPairs_mem {z x y : ℕ} : (x, y) ∈ markovPairs z ↔ MarkovTriple x y z := by
  unfold markovPairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    have hle := h
    obtain ⟨_, hxy, hyz, _⟩ := hle
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem markovUniqueness_iff : MarkovUniqueness ↔ ∀ z, ¬ CounterexampleAt z := by
  constructor
  · intro hu z hc
    unfold CounterexampleAt at hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hc
    have hp' := markovPairs_mem.mp hp
    have hq' := markovPairs_mem.mp hq
    obtain ⟨h1, h2⟩ := hu z p.1 p.2 q.1 q.2 hp' hq'
    exact hpq (Prod.ext h1 h2)
  · intro hn z x y x' y' h h'
    by_contra hne
    apply hn z
    unfold CounterexampleAt
    apply Finset.one_lt_card.mpr
    refine ⟨(x, y), markovPairs_mem.mpr h, (x', y'), markovPairs_mem.mpr h', ?_⟩
    intro heq
    apply hne
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
