import BBRank.WeakCollatz51.Machine51
import BBRank.Core.Copy

/-! Symbolic tape operations for the actual merged 51-state machine. The left list is stored nearest-cell first; the right list includes the head. -/

namespace BBRank.WeakCollatz51

open Multi Turing

abbrev Bits := List (Fin 2)
abbrev ones (n : ℕ) : Bits := List.replicate n 1
abbrev zeros (n : ℕ) : Bits := List.replicate n 0

def cfg (q : Fin 51) (L R : Bits) : Cfg 51 2 := ⟨q, Tape.mk₂ L R⟩
abbrev Reach (a b : Cfg 51 2) := ReachesM M51.machine a b

theorem Reach.refl (c : Cfg 51 2) : Reach c c := ReachesM.refl _ _
theorem Reach.trans {a b c : Cfg 51 2} (h : Reach a b) (h' : Reach b c) : Reach a c :=
  ReachesM.trans _ h h'

theorem rep_cons (n : ℕ) (a : Fin 2) (R : Bits) :
    List.replicate n a ++ a :: R = a :: (List.replicate n a ++ R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem stepR {q q' : Fin 51} {a w : Fin 2}
    (h : M51.machine q a = some (q', ⟨.right, w⟩)) (L R : Bits) :
    Multi.step M51.machine (cfg q L (a :: R)) = some (cfg q' (w :: L) R) := by
  simp [Multi.step, cfg, Tape.mk₂, Tape.mk', Tape.write, Tape.move, h]

theorem stepL {q q' : Fin 51} {a w : Fin 2}
    (h : M51.machine q a = some (q', ⟨.left, w⟩)) (L R : Bits) (b : Fin 2) :
    Multi.step M51.machine (cfg q (b :: L) (a :: R)) = some (cfg q' L (b :: w :: R)) := by
  simp [Multi.step, cfg, Tape.mk₂, Tape.mk', Tape.write, Tape.move, h]

theorem goR {q q' : Fin 51} {a w : Fin 2}
    (h : M51.machine q a = some (q', ⟨.right, w⟩)) (L R : Bits) :
    Reach (cfg q L (a :: R)) (cfg q' (w :: L) R) :=
  ReachesM.of_step _ (stepR h L R)

theorem goL {q q' : Fin 51} {a w : Fin 2}
    (h : M51.machine q a = some (q', ⟨.left, w⟩)) (L R : Bits) (b : Fin 2) :
    Reach (cfg q (b :: L) (a :: R)) (cfg q' L (b :: w :: R)) :=
  ReachesM.of_step _ (stepL h L R b)

/-- A right sweep across any finite run, not a bounded simulation. -/
theorem scanR {q : Fin 51} {a : Fin 2}
    (h : M51.machine q a = some (q, ⟨.right, a⟩)) (m : ℕ) (L R : Bits) :
    Reach (cfg q L (List.replicate m a ++ R)) (cfg q (List.replicate m a ++ L) R) := by
  induction m generalizing L with
  | zero => exact Reach.refl _
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact (goR h L _).trans (by simpa only [rep_cons] using ih (a :: L))

/-- A right sweep that rewrites every cell of a run. -/
theorem sweepR {q : Fin 51} {a w : Fin 2}
    (h : M51.machine q a = some (q, ⟨.right, w⟩)) (m : ℕ) (L R : Bits) :
    Reach (cfg q L (List.replicate m a ++ R)) (cfg q (List.replicate m w ++ L) R) := by
  induction m generalizing L with
  | zero => exact Reach.refl _
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact (goR h L _).trans (by simpa only [rep_cons] using ih (w :: L))

/-- A left sweep across any finite run; the starting and ending head cells both contain `a`. -/
theorem scanL {q : Fin 51} {a : Fin 2}
    (h : M51.machine q a = some (q, ⟨.left, a⟩)) (m : ℕ) (L R : Bits) :
    Reach (cfg q (List.replicate m a ++ L) (a :: R))
      (cfg q L (a :: (List.replicate m a ++ R))) := by
  induction m generalizing R with
  | zero => exact Reach.refl _
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact (goL h _ R a).trans (by simpa only [rep_cons] using ih (a :: R))

/-- Cross the entire nonempty left run and land on its boundary cell. -/
theorem scanL_stop {q : Fin 51} {a : Fin 2}
    (h : M51.machine q a = some (q, ⟨.left, a⟩)) (m : ℕ) (L R : Bits) (b : Fin 2) :
    Reach (cfg q (List.replicate m a ++ b :: L) (a :: R))
      (cfg q L (b :: (List.replicate (m + 1) a ++ R))) := by
  exact (scanL h m (b :: L) R).trans (by
    simpa only [List.replicate_succ, List.cons_append] using goL h L (List.replicate m a ++ R) b)

/-- Enter a leftward scan across a possibly empty run, including the entry transition. -/
theorem enter_scanL {q q' : Fin 51} {a w x : Fin 2}
    (he : M51.machine q a = some (q', ⟨.left, w⟩))
    (hs : M51.machine q' x = some (q', ⟨.left, x⟩))
    (m : ℕ) (L R : Bits) (b : Fin 2) :
    Reach (cfg q (List.replicate m x ++ b :: L) (a :: R))
      (cfg q' L (b :: (List.replicate m x ++ w :: R))) := by
  cases m with
  | zero => exact goL he L R b
  | succ m =>
    exact (goL he (List.replicate m x ++ b :: L) R x).trans (scanL_stop hs m L (w :: R) b)

theorem blank_tail (R : Bits) (m : ℕ) :
    ListBlank.mk (R ++ zeros m) = ListBlank.mk R := by
  apply Quotient.sound
  exact Or.inr ⟨m, rfl⟩

@[simp] theorem cfg_blanks (q : Fin 51) (L R : Bits) (m : ℕ) :
    cfg q L (R ++ zeros m) = cfg q L R := by
  simp only [cfg, Tape.mk₂, blank_tail]

@[simp] theorem cfg_left_blanks (q : Fin 51) (L R : Bits) (m : ℕ) :
    cfg q (L ++ zeros m) R = cfg q L R := by
  simp only [cfg, Tape.mk₂, blank_tail]

@[simp] theorem cfg_left_zeros (q : Fin 51) (R : Bits) (m : ℕ) :
    cfg q (zeros m) R = cfg q [] R := cfg_left_blanks q [] R m

@[simp] theorem cfg_zeros (q : Fin 51) (L : Bits) (m : ℕ) :
    cfg q L (zeros m) = cfg q L [] := cfg_blanks q L [] m

@[simp] theorem cfg_zero_nil (q : Fin 51) (L : Bits) :
    cfg q L [0] = cfg q L [] := rfl

@[simp] theorem cfg_zero_zero_nil (q : Fin 51) (L : Bits) :
    cfg q L [0, 0] = cfg q L [] := cfg_zeros q L 2

end BBRank.WeakCollatz51
