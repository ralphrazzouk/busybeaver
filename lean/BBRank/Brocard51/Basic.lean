import BBRank.Brocard51.Machine51
import BBRank.Core.Copy

/-! Symbolic zipper semantics for the actual merged table. Left lists are nearest-cell first; right lists include the head. Only `table_eq` is a finite computation. -/

namespace BBRank.Brocard51

open Multi Turing
open M51 (machine)

abbrev Bits := List (Fin 2)
abbrev ones (n : ℕ) : Bits := List.replicate n 1

def cfg (q : Fin 51) (L R : Bits) : Multi.Cfg 51 2 := ⟨q, Tape.mk₂ L R⟩
abbrev Runs (a b : Multi.Cfg 51 2) := ReachesM machine a b

scoped infix:50 " ~~ " => Runs
instance : Trans Runs Runs Runs where
  trans := ReachesM.trans machine

def decoded (q : Fin 51) (s : Fin 2) : Option (Fin 51 × Multi.Stmt 2) :=
  match q.val, s.val with
  | 0, 0 => some (44, ⟨.right, 1⟩) | 0, _ => some (48, ⟨.right, 0⟩)
  | 1, 0 => some (8, ⟨.right, 0⟩) | 1, _ => some (2, ⟨.right, 0⟩)
  | 2, 0 => some (3, ⟨.right, 0⟩) | 2, _ => some (2, ⟨.right, 1⟩)
  | 3, 0 => some (4, ⟨.right, 1⟩) | 3, _ => some (3, ⟨.right, 1⟩)
  | 4, 0 => some (50, ⟨.left, 0⟩) | 4, _ => some (5, ⟨.right, 1⟩)
  | 5, 0 => some (50, ⟨.left, 0⟩) | 5, _ => some (6, ⟨.left, 0⟩)
  | 6, 0 => some (7, ⟨.left, 0⟩) | 6, _ => some (6, ⟨.left, 1⟩)
  | 7, 0 => some (1, ⟨.right, 1⟩) | 7, _ => some (7, ⟨.left, 1⟩)
  | 8, 0 => some (9, ⟨.right, 1⟩) | 8, _ => some (8, ⟨.right, 1⟩)
  | 9, 0 => some (31, ⟨.left, 0⟩) | 9, _ => some (10, ⟨.right, 1⟩)
  | 10, 0 => some (31, ⟨.left, 0⟩) | 10, _ => some (11, ⟨.right, 1⟩)
  | 11, 0 => some (31, ⟨.left, 0⟩) | 11, _ => some (12, ⟨.right, 0⟩)
  | 12, 0 => some (16, ⟨.left, 0⟩) | 12, _ => some (13, ⟨.left, 1⟩)
  | 13, 0 => some (14, ⟨.left, 0⟩) | 13, _ => some (15, ⟨.left, 0⟩)
  | 14, 0 => some (13, ⟨.right, 1⟩) | 14, _ => some (14, ⟨.left, 1⟩)
  | 15, 0 => some (1, ⟨.right, 0⟩) | 15, _ => some (15, ⟨.left, 1⟩)
  | 16, 0 => some (17, ⟨.left, 0⟩) | 16, _ => some (27, ⟨.right, 1⟩)
  | 17, 0 => some (18, ⟨.left, 0⟩) | 17, _ => some (17, ⟨.left, 1⟩)
  | 18, 0 => some (19, ⟨.left, 0⟩) | 18, _ => some (18, ⟨.left, 1⟩)
  | 19, 0 => some (16, ⟨.right, 0⟩) | 19, _ => some (20, ⟨.left, 1⟩)
  | 20, 0 => some (16, ⟨.right, 0⟩) | 20, _ => some (21, ⟨.left, 1⟩)
  | 21, 0 => some (16, ⟨.right, 0⟩) | 21, _ => some (22, ⟨.left, 1⟩)
  | 22, 0 => some (16, ⟨.right, 0⟩) | 22, _ => some (23, ⟨.left, 1⟩)
  | 23, 0 => some (16, ⟨.right, 0⟩) | 23, _ => some (24, ⟨.left, 1⟩)
  | 24, 0 => some (16, ⟨.right, 0⟩) | 24, _ => some (25, ⟨.left, 1⟩)
  | 25, 0 => some (16, ⟨.right, 0⟩) | 25, _ => some (26, ⟨.left, 1⟩)
  | 26, 0 => some (16, ⟨.right, 0⟩) | 26, _ => none
  | 27, 0 => some (28, ⟨.right, 0⟩) | 27, _ => some (27, ⟨.right, 1⟩)
  | 28, 0 => some (29, ⟨.right, 0⟩) | 28, _ => some (28, ⟨.right, 1⟩)
  | 29, 0 => some (30, ⟨.right, 1⟩) | 29, _ => some (29, ⟨.right, 1⟩)
  | 30, 0 => some (31, ⟨.left, 0⟩) | 30, _ => some (46, ⟨.left, 0⟩)
  | 31, 0 => some (32, ⟨.right, 1⟩) | 31, _ => some (31, ⟨.left, 1⟩)
  | 32, 0 => some (30, ⟨.left, 0⟩) | 32, _ => some (32, ⟨.right, 1⟩)
  | 33, 0 => some (34, ⟨.left, 0⟩) | 33, _ => some (33, ⟨.left, 1⟩)
  | 34, 0 => some (35, ⟨.right, 0⟩) | 34, _ => some (34, ⟨.left, 1⟩)
  | 35, 0 => some (44, ⟨.right, 0⟩) | 35, _ => some (36, ⟨.right, 0⟩)
  | 36, 0 => some (37, ⟨.right, 0⟩) | 36, _ => some (36, ⟨.right, 1⟩)
  | 37, 0 => some (42, ⟨.left, 0⟩) | 37, _ => some (38, ⟨.right, 0⟩)
  | 38, 0 => some (39, ⟨.right, 0⟩) | 38, _ => some (38, ⟨.right, 1⟩)
  | 39, 0 => some (40, ⟨.left, 1⟩) | 39, _ => some (39, ⟨.right, 1⟩)
  | 40, 0 => some (41, ⟨.left, 0⟩) | 40, _ => some (40, ⟨.left, 1⟩)
  | 41, 0 => some (37, ⟨.right, 1⟩) | 41, _ => some (41, ⟨.left, 1⟩)
  | 42, 0 => some (43, ⟨.left, 0⟩) | 42, _ => some (42, ⟨.left, 1⟩)
  | 43, 0 => some (35, ⟨.right, 1⟩) | 43, _ => some (43, ⟨.left, 1⟩)
  | 44, 0 => some (45, ⟨.right, 1⟩) | 44, _ => some (44, ⟨.right, 1⟩)
  | 45, 0 => some (46, ⟨.right, 1⟩) | 45, _ => some (45, ⟨.right, 1⟩)
  | 46, 0 => some (47, ⟨.left, 1⟩) | 46, _ => some (33, ⟨.left, 0⟩)
  | 47, 0 => some (0, ⟨.right, 1⟩) | 47, _ => some (47, ⟨.left, 1⟩)
  | 48, _ => some (49, ⟨.right, 0⟩)
  | 49, _ => some (1, ⟨.left, 0⟩)
  | _, 0 => some (31, ⟨.left, 1⟩) | _, _ => some (50, ⟨.left, 1⟩)

theorem table_eq : ∀ q s, machine q s = decoded q s := by native_decide

theorem stepR {q q' : Fin 51} {a w : Fin 2} (L R : Bits)
    (h : machine q a = some (q', ⟨.right, w⟩)) :
    Multi.step machine (cfg q L (a :: R)) = some (cfg q' (w :: L) R) := by
  simp [Multi.step, cfg, Tape.mk₂, Tape.mk', Tape.write, Tape.move, ListBlank.head_mk,
    ListBlank.tail_mk, ListBlank.cons_mk, h]

theorem stepL {q q' : Fin 51} {a w b : Fin 2} (L R : Bits)
    (h : machine q a = some (q', ⟨.left, w⟩)) :
    Multi.step machine (cfg q (b :: L) (a :: R)) = some (cfg q' L (b :: w :: R)) := by
  simp [Multi.step, cfg, Tape.mk₂, Tape.mk', Tape.write, Tape.move, ListBlank.head_mk,
    ListBlank.tail_mk, ListBlank.cons_mk, h]

/-- One symbolic step; the table lookup is kernel reduction of the already checked finite table. -/
macro "tm_right" : tactic => `(tactic| exact ReachesM.of_step machine (stepR _ _ (by simp [table_eq, decoded])))
macro "tm_left" : tactic => `(tactic| exact ReachesM.of_step machine (stepL _ _ (by simp [table_eq, decoded])))

@[simp] theorem ones_zero : ones 0 = [] := rfl
 theorem ones_succ (n : ℕ) : ones (n + 1) = 1 :: ones n := List.replicate_succ _ _
 theorem ones_add (a b : ℕ) : ones (a + b) = ones a ++ ones b := List.replicate_add _ _ _
 theorem ones_snoc (n : ℕ) : ones n ++ [1] = ones (n + 1) := by
  rw [ones_add]; rfl

theorem ones_push (n : ℕ) (L : Bits) : ones n ++ 1 :: L = ones (n + 1) ++ L := by
  rw [← ones_snoc, List.append_assoc, List.singleton_append]

/-- Scan any number of ones to the right, preserving arbitrary outside tape. -/
theorem scanR (q : Fin 51) (h : machine q 1 = some (q, ⟨.right, 1⟩))
    (t : ℕ) (L R : Bits) :
    Runs (cfg q L (ones t ++ R)) (cfg q (ones t ++ L) R) := by
  induction t generalizing L with
  | zero => exact ReachesM.refl _ _
  | succ t ih =>
    simp only [ones_succ, List.cons_append]
    refine (ReachesM.of_step machine (stepR _ _ h)).trans machine ?_
    simpa only [ones_push, ones_succ, List.cons_append] using ih (1 :: L)

/-- Scan left over an arbitrary run of ones, stopping on the explicitly supplied cell `b`. -/
theorem scanL (q : Fin 51) (h : machine q 1 = some (q, ⟨.left, 1⟩))
    (t : ℕ) (L R : Bits) (b : Fin 2) :
    Runs (cfg q (ones t ++ b :: L) (1 :: R))
      (cfg q L (b :: (ones (t + 1) ++ R))) := by
  induction t generalizing R with
  | zero => exact ReachesM.of_step machine (stepL _ _ h)
  | succ t ih =>
    simp only [ones_succ, List.cons_append]
    refine (ReachesM.of_step machine (stepL _ _ h)).trans machine ?_
    simpa only [ones_push, ones_succ, List.cons_append] using ih (1 :: R)

/-- Boundary-to-boundary left scan, including the zero-length case. -/
theorem scanL₀ (q : Fin 51) (h : machine q 1 = some (q, ⟨.left, 1⟩))
    (t : ℕ) (L R : Bits) (b : Fin 2) :
    Runs (cfg q (List.drop 1 (ones t ++ b :: L)) ((ones t ++ [b]).take 1 ++ R))
      (cfg q L (b :: (ones t ++ R))) := by
  cases t with
  | zero => exact ReachesM.refl _ _
  | succ t => simpa [ones_succ] using scanL q h t L R b

/-- Take a left-moving transition, then cross a block of `t` ones; no assumption about the outside tape. -/
theorem left_block (q q' : Fin 51) (a w b : Fin 2)
    (h : machine q a = some (q', ⟨.left, w⟩))
    (hs : machine q' 1 = some (q', ⟨.left, 1⟩)) (t : ℕ) (L R : Bits) :
    Runs (cfg q (ones t ++ b :: L) (a :: R))
      (cfg q' L (b :: (ones t ++ w :: R))) := by
  cases t with
  | zero => exact ReachesM.of_step machine (stepL _ _ h)
  | succ t =>
    simp only [ones_succ, List.cons_append]
    exact (ReachesM.of_step machine (stepL _ _ h)).trans machine (scanL q' hs t L (w :: R) b)

macro "row" : tactic => `(tactic| simp [table_eq, decoded])

@[simp] theorem cfg_right_blank (q : Fin 51) (L R : Bits) : cfg q L (R ++ [0]) = cfg q L R := by
  have h : ListBlank.mk (R ++ [0]) = ListBlank.mk R :=
    Quotient.sound' (Or.inr ⟨1, rfl⟩)
  simp only [cfg, Tape.mk₂, h]

@[simp] theorem cfg_left_blank (q : Fin 51) (L R : Bits) : cfg q (L ++ [0]) R = cfg q L R := by
  have h : ListBlank.mk (L ++ [0]) = ListBlank.mk L :=
    Quotient.sound' (Or.inr ⟨1, rfl⟩)
  simp only [cfg, Tape.mk₂, h]

end BBRank.Brocard51
