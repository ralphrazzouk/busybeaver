import BBRank.WeakCollatz51.Tape

/-! Names and finite row certificates for the generated table, including both branches of each merged state. -/

namespace BBRank.WeakCollatz51

namespace State
abbrev O5 : Fin 51 := 0
abbrev V2 : Fin 51 := 1
abbrev V2b : Fin 51 := 2
abbrev V3 : Fin 51 := 3
abbrev V3b : Fin 51 := 4
abbrev V4 : Fin 51 := 5
abbrev E1 : Fin 51 := 6
abbrev E2 : Fin 51 := 7
abbrev OA : Fin 51 := 8
abbrev OB : Fin 51 := 9
abbrev O2 : Fin 51 := 10
abbrev O3 : Fin 51 := 11
abbrev O4 : Fin 51 := 12
abbrev O6 : Fin 51 := 13
abbrev O7 : Fin 51 := 14
abbrev O9 : Fin 51 := 15
abbrev CI1 : Fin 51 := 16
abbrev CI3 : Fin 51 := 17
abbrev CI4 : Fin 51 := 18
abbrev CI5 : Fin 51 := 19
abbrev Q8 : Fin 51 := 20
abbrev Q2 : Fin 51 := 21
abbrev Q3 : Fin 51 := 22
abbrev Q4 : Fin 51 := 23
abbrev Q6 : Fin 51 := 24
abbrev Q7 : Fin 51 := 25
abbrev F1 : Fin 51 := 26
abbrev F2 : Fin 51 := 27
abbrev Q5x : Fin 51 := 28
abbrev Q6x : Fin 51 := 29
abbrev D1 : Fin 51 := 30
abbrev D3 : Fin 51 := 31
abbrev D4 : Fin 51 := 32
abbrev D4b : Fin 51 := 33
abbrev D6 : Fin 51 := 34
abbrev D7 : Fin 51 := 35
abbrev D8 : Fin 51 := 36
abbrev NR : Fin 51 := 37
abbrev NA : Fin 51 := 38
abbrev NC : Fin 51 := 39
abbrev ND : Fin 51 := 40
abbrev NE : Fin 51 := 41
abbrev NF : Fin 51 := 42
abbrev NG : Fin 51 := 43
abbrev NI : Fin 51 := 44
abbrev NJ : Fin 51 := 45
abbrev NK : Fin 51 := 46
abbrev NL : Fin 51 := 47
abbrev NM : Fin 51 := 48
abbrev NN : Fin 51 := 49
abbrev NO : Fin 51 := 50
end State

open State

private def r (q : Fin 51) (w : Fin 2) : Option (Fin 51 × Multi.Stmt 2) := some (q, ⟨.right, w⟩)
private def l (q : Fin 51) (w : Fin 2) : Option (Fin 51 × Multi.Stmt 2) := some (q, ⟨.left, w⟩)

private def explicitRows (q : Fin 51) (s : Fin 2) : Option (Fin 51 × Multi.Stmt 2) :=
  let p := match q.val with
  | 0 => (l O6 1, r D6 0)
  | 1 => (l OA 0, r V2b 0)
  | 2 => (l E1 0, l V3 1)
  | 3 => (l V3 0, r V3b 1)
  | 4 => (r V4 1, l CI1 0)
  | 5 => (r V4 0, r V2 0)
  | 6 => (l E1 0, r E2 1)
  | 7 => (l CI1 1, l Q8 0)
  | 8 => (l OA 0, l OB 1)
  | 9 => (r O2 0, l OB 1)
  | 10 => (r O9 1, r O3 0)
  | 11 => (r O4 0, r O3 1)
  | 12 => (r O5 1, r O4 1)
  | 13 => (l O7 0, l O6 1)
  | 14 => (r O2 1, l O7 1)
  | 15 => (l V3b 0, r O9 1)
  | 16 => (l CI3 0, l CI1 1)
  | 17 => (r CI4 0, l CI3 1)
  | 18 => (r NG 1, r CI5 0)
  | 19 => (r E2 0, r CI5 1)
  | 20 => (l Q2 0, l Q8 1)
  | 21 => (r Q3 1, l Q2 1)
  | 22 => (r Q5x 0, r Q4 0)
  | 23 => (r Q6 0, r Q4 1)
  | 24 => (r Q7 1, r Q6 1)
  | 25 => (l F1 0, l Q8 0)
  | 26 => (l F2 0, l F1 1)
  | 27 => (l D3 1, l F2 1)
  | 28 => (r Q6x 1, r Q5x 1)
  | 29 => (none, l D1 1)
  | 30 => (l D3 0, l D1 1)
  | 31 => (l D4 0, l D3 1)
  | 32 => (r NR 0, l D4b 1)
  | 33 => (r O5 0, l D4b 1)
  | 34 => (r D7 0, r D6 1)
  | 35 => (r D8 0, r D7 1)
  | 36 => (r V4 0, r V4 1)
  | 37 => (r NR 0, r NA 1)
  | 38 => (r NC 1, r NA 1)
  | 39 => (l ND 0, r NC 0)
  | 40 => (l ND 0, l NE 1)
  | 41 => (r NF 0, l NE 1)
  | 42 => (r D8 0, r NG 0)
  | 43 => (r NI 0, r NG 1)
  | 44 => (l NJ 1, r NI 1)
  | 45 => (l NK 0, l NJ 1)
  | 46 => (l NL 0, l NK 1)
  | 47 => (l NM 0, l NL 1)
  | 48 => (r NN 1, l NM 1)
  | 49 => (r NO 0, r NN 1)
  | _ => (r NF 1, r NO 1)
  if s = 0 then p.1 else p.2

private theorem rows_verified : ∀ q s, M51.machine q s = explicitRows q s := by native_decide

/-- This tactic reduces only the finite, exhaustively certified transition table. -/
macro "row" : tactic => `(tactic| simp [rows_verified, explicitRows, r, l])

end BBRank.WeakCollatz51
