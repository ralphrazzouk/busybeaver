import BBRank.WeakCollatz43.Tape

/-! Exhaustive row certificates for the unchanged generated 43-state table. -/

namespace BBRank.WeakCollatz43

namespace State
abbrev OB : Fin 43 := 0
abbrev V2 : Fin 43 := 1
abbrev V2b : Fin 43 := 2
abbrev V3 : Fin 43 := 3
abbrev V3b : Fin 43 := 4
abbrev V4 : Fin 43 := 5
abbrev E1 : Fin 43 := 6
abbrev OA : Fin 43 := 7
abbrev O2 : Fin 43 := 8
abbrev O3 : Fin 43 := 9
abbrev O4 : Fin 43 := 10
abbrev O5 : Fin 43 := 11
abbrev O6 : Fin 43 := 12
abbrev O7 : Fin 43 := 13
abbrev O9 : Fin 43 := 14
abbrev CI1 : Fin 43 := 15
abbrev CI3 : Fin 43 := 16
abbrev CI4 : Fin 43 := 17
abbrev CI5 : Fin 43 := 18
abbrev Q8 : Fin 43 := 19
abbrev Q2 : Fin 43 := 20
abbrev Q3 : Fin 43 := 21
abbrev Q4 : Fin 43 := 22
abbrev Q6 : Fin 43 := 23
abbrev Q7 : Fin 43 := 24
abbrev Q5x : Fin 43 := 25
abbrev Q6x : Fin 43 := 26
abbrev D1 : Fin 43 := 27
abbrev D4 : Fin 43 := 28
abbrev D6 : Fin 43 := 29
abbrev D7 : Fin 43 := 30
abbrev NA : Fin 43 := 31
abbrev NC : Fin 43 := 32
abbrev ND : Fin 43 := 33
abbrev NE : Fin 43 := 34
abbrev NF : Fin 43 := 35
abbrev NG : Fin 43 := 36
abbrev NI : Fin 43 := 37
abbrev NJ : Fin 43 := 38
abbrev NK : Fin 43 := 39
abbrev CT : Fin 43 := 40
abbrev CS : Fin 43 := 41
abbrev CE : Fin 43 := 42
end State

open State

private def r (q : Fin 43) (w : Fin 2) : Option (Fin 43 × Multi.Stmt 2) := some (q, ⟨.right, w⟩)
private def l (q : Fin 43) (w : Fin 2) : Option (Fin 43 × Multi.Stmt 2) := some (q, ⟨.left, w⟩)

private def explicitRows (q : Fin 43) (s : Fin 2) : Option (Fin 43 × Multi.Stmt 2) :=
  let p := match q.val with
  | 0 => (r O2 0, l OB 1)
  | 1 => (l OA 0, r V2b 0)
  | 2 => (l E1 0, l V3 1)
  | 3 => (l V3 0, r V3b 1)
  | 4 => (r V4 1, l CI1 0)
  | 5 => (r V4 0, r V2 0)
  | 6 => (l E1 0, r O7 1)
  | 7 => (l OA 0, l OB 1)
  | 8 => (r O9 1, r O3 0)
  | 9 => (r O4 0, r O3 1)
  | 10 => (r O5 1, r O4 1)
  | 11 => (l O6 1, r V4 1)
  | 12 => (l O7 0, l O6 1)
  | 13 => (r O2 1, l O7 1)
  | 14 => (l V3b 0, r O9 1)
  | 15 => (l CI3 0, l CI1 1)
  | 16 => (l D4 0, l CI3 1)
  | 17 => (l Q8 1, r CI5 0)
  | 18 => (r Q7 0, r CI5 1)
  | 19 => (l Q2 0, l Q8 1)
  | 20 => (r Q3 1, l Q2 1)
  | 21 => (r Q5x 0, r Q4 0)
  | 22 => (r Q6 0, r Q4 1)
  | 23 => (r Q7 1, r Q6 1)
  | 24 => (l CI3 0, l Q8 0)
  | 25 => (r Q6x 1, r Q5x 1)
  | 26 => (none, l D1 1)
  | 27 => (r O5 0, l D1 1)
  | 28 => (l CT 1, l D4 1)
  | 29 => (r CI4 0, r D6 1)
  | 30 => (r O5 0, r D7 1)
  | 31 => (r NC 1, r NA 1)
  | 32 => (l ND 0, r NC 0)
  | 33 => (l ND 0, l NE 1)
  | 34 => (r NF 0, l NE 1)
  | 35 => (r O5 0, r NG 0)
  | 36 => (r NI 0, r NG 1)
  | 37 => (l NJ 1, r NI 1)
  | 38 => (l NK 0, l NJ 1)
  | 39 => (r NF 1, l NK 1)
  | 40 => (r D6 0, l CS 1)
  | 41 => (r CE 1, r D7 1)
  | _ => (r NA 0, r CE 0)
  if s = 0 then p.1 else p.2

private theorem rows_verified : ∀ q s, M43.machine q s = explicitRows q s := by native_decide

macro "row43" : tactic => `(tactic| simp [rows_verified, explicitRows, r, l])

end BBRank.WeakCollatz43
