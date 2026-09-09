import BBLadder.Legendre.Abstract129

/-!
# The 9 registers of the Legendre program, as a record -- GENERATED

`tools/gen_regs.py`. Field order is declaration order in the TMBuilder program; in the register
file the first-declared register is rightmost (index 201) and the last is at index 193.
-/

namespace BBLadder.Legendre.F129

open Multi Multi.Framework

structure R9 where
  n : ℕ
  p : ℕ
  cnt : ℕ
  fnd : ℕ
  d : ℕ
  c : ℕ
  r : ℕ
  fl : ℕ
  s : ℕ
  deriving Repr, DecidableEq

/-- The dead prefix of the register file: 193 registers, all `0` but index 132. -/
def deadPrefix : List ℕ := List.replicate 132 0 ++ 1 :: List.replicate 60 0

@[simp] theorem deadPrefix_length : deadPrefix.length = 193 := by
  rw [deadPrefix, List.length_append, List.length_replicate, List.length_cons,
    List.length_replicate]

/-- The register file, first-declared register rightmost. -/
def R9.toList (r : R9) : List ℕ :=
  deadPrefix ++ [r.s, r.fl, r.r, r.c, r.d, r.fnd, r.cnt, r.p, r.n]

@[simp] theorem R9.toList_length (r : R9) : r.toList.length = 202 := by
  rw [R9.toList, List.length_append, deadPrefix_length]; rfl

/-- "Nothing selected" is the file's length. -/
def NREG : ℕ := 202

section Access
variable (r : R9) (φ : ℕ → ℕ)

/-- Reading past the dead prefix. -/
theorem toList_getD (j : ℕ) :
    r.toList.getD (193 + j) 0 = [r.s, r.fl, r.r, r.c, r.d, r.fnd, r.cnt, r.p, r.n].getD j 0 := by
  have h := getD_append_add deadPrefix [r.s, r.fl, r.r, r.c, r.d, r.fnd, r.cnt, r.p, r.n] j
  rw [deadPrefix_length] at h
  exact h

/-- Writing past the dead prefix. -/
theorem toList_set (j : ℕ) (v : ℕ) :
    r.toList.set (193 + j) v
      = deadPrefix ++ [r.s, r.fl, r.r, r.c, r.d, r.fnd, r.cnt, r.p, r.n].set j v := by
  have h := set_append_add deadPrefix [r.s, r.fl, r.r, r.c, r.d, r.fnd, r.cnt, r.p, r.n] j v
  rw [deadPrefix_length] at h
  exact h

theorem getD_s : r.toList.getD 193 0 = r.s := by
  rw [show (193:ℕ) = 193 + 0 from rfl, toList_getD]; rfl
theorem upd_s : upd r.toList 193 φ = R9.toList {r with s := φ r.s} := by
  rw [upd, getD_s, show (193:ℕ) = 193 + 0 from rfl, toList_set]; rfl
theorem getD_fl : r.toList.getD 194 0 = r.fl := by
  rw [show (194:ℕ) = 193 + 1 from rfl, toList_getD]; rfl
theorem upd_fl : upd r.toList 194 φ = R9.toList {r with fl := φ r.fl} := by
  rw [upd, getD_fl, show (194:ℕ) = 193 + 1 from rfl, toList_set]; rfl
theorem getD_r : r.toList.getD 195 0 = r.r := by
  rw [show (195:ℕ) = 193 + 2 from rfl, toList_getD]; rfl
theorem upd_r : upd r.toList 195 φ = R9.toList {r with r := φ r.r} := by
  rw [upd, getD_r, show (195:ℕ) = 193 + 2 from rfl, toList_set]; rfl
theorem getD_c : r.toList.getD 196 0 = r.c := by
  rw [show (196:ℕ) = 193 + 3 from rfl, toList_getD]; rfl
theorem upd_c : upd r.toList 196 φ = R9.toList {r with c := φ r.c} := by
  rw [upd, getD_c, show (196:ℕ) = 193 + 3 from rfl, toList_set]; rfl
theorem getD_d : r.toList.getD 197 0 = r.d := by
  rw [show (197:ℕ) = 193 + 4 from rfl, toList_getD]; rfl
theorem upd_d : upd r.toList 197 φ = R9.toList {r with d := φ r.d} := by
  rw [upd, getD_d, show (197:ℕ) = 193 + 4 from rfl, toList_set]; rfl
theorem getD_fnd : r.toList.getD 198 0 = r.fnd := by
  rw [show (198:ℕ) = 193 + 5 from rfl, toList_getD]; rfl
theorem upd_fnd : upd r.toList 198 φ = R9.toList {r with fnd := φ r.fnd} := by
  rw [upd, getD_fnd, show (198:ℕ) = 193 + 5 from rfl, toList_set]; rfl
theorem getD_cnt : r.toList.getD 199 0 = r.cnt := by
  rw [show (199:ℕ) = 193 + 6 from rfl, toList_getD]; rfl
theorem upd_cnt : upd r.toList 199 φ = R9.toList {r with cnt := φ r.cnt} := by
  rw [upd, getD_cnt, show (199:ℕ) = 193 + 6 from rfl, toList_set]; rfl
theorem getD_p : r.toList.getD 200 0 = r.p := by
  rw [show (200:ℕ) = 193 + 7 from rfl, toList_getD]; rfl
theorem upd_p : upd r.toList 200 φ = R9.toList {r with p := φ r.p} := by
  rw [upd, getD_p, show (200:ℕ) = 193 + 7 from rfl, toList_set]; rfl
theorem getD_n : r.toList.getD 201 0 = r.n := by
  rw [show (201:ℕ) = 193 + 8 from rfl, toList_getD]; rfl
theorem upd_n : upd r.toList 201 φ = R9.toList {r with n := φ r.n} := by
  rw [upd, getD_n, show (201:ℕ) = 193 + 8 from rfl, toList_set]; rfl

end Access

end BBLadder.Legendre.F129
