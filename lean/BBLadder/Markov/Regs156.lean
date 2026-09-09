import BBLadder.Markov.Abstract156

/-!
# The ten registers, as a record

The boot lays down 202 registers. The program uses the rightmost ten (first-declared register
rightmost, so `z` is at index 201 and the scratch register `s` at 192); index 132 holds a `1`
from the boot and is never touched; everything else is `0` forever. Reasoning about a 202-cell
list at concrete indices is slow and brittle, so this file gives the ten a record `R10`, an
embedding `toList`, and lemmas that turn `getD` / `upd` at each index into a field access /
field update. Above this file no proof mentions an index.
-/

namespace BBLadder.Markov.F156

open Multi Multi.Framework

/-- The program's registers. Field order is declaration order in `markov_tme.py`. -/
structure R10 where
  z : ℕ
  d0 : ℕ
  d : ℕ
  c : ℕ
  e0 : ℕ
  g : ℕ
  e : ℕ
  hr : ℕ
  f : ℕ
  s : ℕ
  deriving Repr, DecidableEq

/-- The dead prefix of the register file: 192 registers, all `0` but index 132. -/
def deadPrefix : List ℕ := List.replicate 132 0 ++ 1 :: List.replicate 59 0

@[simp] theorem deadPrefix_length : deadPrefix.length = 192 := by
  rw [deadPrefix, List.length_append, List.length_replicate, List.length_cons,
    List.length_replicate]

/-- The register file, first-declared register rightmost. -/
def R10.toList (r : R10) : List ℕ :=
  deadPrefix ++ [r.s, r.f, r.hr, r.e, r.g, r.e0, r.c, r.d, r.d0, r.z]

@[simp] theorem R10.toList_length (r : R10) : r.toList.length = 202 := by
  rw [R10.toList, List.length_append, deadPrefix_length]; rfl

/-- "Nothing selected" is the file's length. -/
def NREG : ℕ := 202

section Access
variable (r : R10) (φ : ℕ → ℕ)

/-- Reading past the dead prefix. -/
theorem toList_getD (j : ℕ) :
    r.toList.getD (192 + j) 0 = [r.s, r.f, r.hr, r.e, r.g, r.e0, r.c, r.d, r.d0, r.z].getD j 0 := by
  have h := getD_append_add deadPrefix [r.s, r.f, r.hr, r.e, r.g, r.e0, r.c, r.d, r.d0, r.z] j
  rw [deadPrefix_length] at h
  exact h

/-- Writing past the dead prefix. -/
theorem toList_set (j : ℕ) (v : ℕ) :
    r.toList.set (192 + j) v
      = deadPrefix ++ [r.s, r.f, r.hr, r.e, r.g, r.e0, r.c, r.d, r.d0, r.z].set j v := by
  have h := set_append_add deadPrefix [r.s, r.f, r.hr, r.e, r.g, r.e0, r.c, r.d, r.d0, r.z] j v
  rw [deadPrefix_length] at h
  exact h

theorem getD_s : r.toList.getD 192 0 = r.s := by
  rw [show (192:ℕ) = 192 + 0 from rfl, toList_getD]; rfl
theorem upd_s : upd r.toList 192 φ = R10.toList {r with s := φ r.s} := by
  rw [upd, getD_s, show (192:ℕ) = 192 + 0 from rfl, toList_set]; rfl
theorem getD_f : r.toList.getD 193 0 = r.f := by
  rw [show (193:ℕ) = 192 + 1 from rfl, toList_getD]; rfl
theorem upd_f : upd r.toList 193 φ = R10.toList {r with f := φ r.f} := by
  rw [upd, getD_f, show (193:ℕ) = 192 + 1 from rfl, toList_set]; rfl
theorem getD_hr : r.toList.getD 194 0 = r.hr := by
  rw [show (194:ℕ) = 192 + 2 from rfl, toList_getD]; rfl
theorem upd_hr : upd r.toList 194 φ = R10.toList {r with hr := φ r.hr} := by
  rw [upd, getD_hr, show (194:ℕ) = 192 + 2 from rfl, toList_set]; rfl
theorem getD_e : r.toList.getD 195 0 = r.e := by
  rw [show (195:ℕ) = 192 + 3 from rfl, toList_getD]; rfl
theorem upd_e : upd r.toList 195 φ = R10.toList {r with e := φ r.e} := by
  rw [upd, getD_e, show (195:ℕ) = 192 + 3 from rfl, toList_set]; rfl
theorem getD_g : r.toList.getD 196 0 = r.g := by
  rw [show (196:ℕ) = 192 + 4 from rfl, toList_getD]; rfl
theorem upd_g : upd r.toList 196 φ = R10.toList {r with g := φ r.g} := by
  rw [upd, getD_g, show (196:ℕ) = 192 + 4 from rfl, toList_set]; rfl
theorem getD_e0 : r.toList.getD 197 0 = r.e0 := by
  rw [show (197:ℕ) = 192 + 5 from rfl, toList_getD]; rfl
theorem upd_e0 : upd r.toList 197 φ = R10.toList {r with e0 := φ r.e0} := by
  rw [upd, getD_e0, show (197:ℕ) = 192 + 5 from rfl, toList_set]; rfl
theorem getD_c : r.toList.getD 198 0 = r.c := by
  rw [show (198:ℕ) = 192 + 6 from rfl, toList_getD]; rfl
theorem upd_c : upd r.toList 198 φ = R10.toList {r with c := φ r.c} := by
  rw [upd, getD_c, show (198:ℕ) = 192 + 6 from rfl, toList_set]; rfl
theorem getD_d : r.toList.getD 199 0 = r.d := by
  rw [show (199:ℕ) = 192 + 7 from rfl, toList_getD]; rfl
theorem upd_d : upd r.toList 199 φ = R10.toList {r with d := φ r.d} := by
  rw [upd, getD_d, show (199:ℕ) = 192 + 7 from rfl, toList_set]; rfl
theorem getD_d0 : r.toList.getD 200 0 = r.d0 := by
  rw [show (200:ℕ) = 192 + 8 from rfl, toList_getD]; rfl
theorem upd_d0 : upd r.toList 200 φ = R10.toList {r with d0 := φ r.d0} := by
  rw [upd, getD_d0, show (200:ℕ) = 192 + 8 from rfl, toList_set]; rfl
theorem getD_z : r.toList.getD 201 0 = r.z := by
  rw [show (201:ℕ) = 192 + 9 from rfl, toList_getD]; rfl
theorem upd_z : upd r.toList 201 φ = R10.toList {r with z := φ r.z} := by
  rw [upd, getD_z, show (201:ℕ) = 192 + 9 from rfl, toList_set]; rfl

end Access

end BBLadder.Markov.F156
