import BBRank.Markov140.Abstract140

/-!
# The 9 registers of the Markov140 program, as a record -- GENERATED

`tools/gen_regs.py`. Field order is declaration order in the TMBuilder program; in the register
file the first-declared register is rightmost (index 201) and the last is at index 193.
-/

namespace BBRank.Markov140.F140

open Multi Multi.Framework

structure R9 where
  z : ℕ
  d0 : ℕ
  d : ℕ
  c : ℕ
  e0 : ℕ
  g : ℕ
  e : ℕ
  hr : ℕ
  s : ℕ
  deriving Repr, DecidableEq

/-- The dead prefix of the register file: 193 registers, all `0` but index 132. -/
def deadPrefix : List ℕ := List.replicate 132 0 ++ 1 :: List.replicate 60 0

@[simp] theorem deadPrefix_length : deadPrefix.length = 193 := by
  rw [deadPrefix, List.length_append, List.length_replicate, List.length_cons,
    List.length_replicate]

/-- The register file, first-declared register rightmost. -/
def R9.toList (r : R9) : List ℕ :=
  deadPrefix ++ [r.s, r.hr, r.e, r.g, r.e0, r.c, r.d, r.d0, r.z]

@[simp] theorem R9.toList_length (r : R9) : r.toList.length = 202 := by
  rw [R9.toList, List.length_append, deadPrefix_length]; rfl

/-- "Nothing selected" is the file's length. -/
def NREG : ℕ := 202

section Access
variable (r : R9) (φ : ℕ → ℕ)

/-- Reading past the dead prefix. -/
theorem toList_getD (j : ℕ) :
    r.toList.getD (193 + j) 0 = [r.s, r.hr, r.e, r.g, r.e0, r.c, r.d, r.d0, r.z].getD j 0 := by
  have h := getD_append_add deadPrefix [r.s, r.hr, r.e, r.g, r.e0, r.c, r.d, r.d0, r.z] j
  rw [deadPrefix_length] at h
  exact h

/-- Writing past the dead prefix. -/
theorem toList_set (j : ℕ) (v : ℕ) :
    r.toList.set (193 + j) v
      = deadPrefix ++ [r.s, r.hr, r.e, r.g, r.e0, r.c, r.d, r.d0, r.z].set j v := by
  have h := set_append_add deadPrefix [r.s, r.hr, r.e, r.g, r.e0, r.c, r.d, r.d0, r.z] j v
  rw [deadPrefix_length] at h
  exact h

theorem getD_s : r.toList.getD 193 0 = r.s := by
  rw [show (193:ℕ) = 193 + 0 from rfl, toList_getD]; rfl
theorem upd_s : upd r.toList 193 φ = R9.toList {r with s := φ r.s} := by
  rw [upd, getD_s, show (193:ℕ) = 193 + 0 from rfl, toList_set]; rfl
theorem getD_hr : r.toList.getD 194 0 = r.hr := by
  rw [show (194:ℕ) = 193 + 1 from rfl, toList_getD]; rfl
theorem upd_hr : upd r.toList 194 φ = R9.toList {r with hr := φ r.hr} := by
  rw [upd, getD_hr, show (194:ℕ) = 193 + 1 from rfl, toList_set]; rfl
theorem getD_e : r.toList.getD 195 0 = r.e := by
  rw [show (195:ℕ) = 193 + 2 from rfl, toList_getD]; rfl
theorem upd_e : upd r.toList 195 φ = R9.toList {r with e := φ r.e} := by
  rw [upd, getD_e, show (195:ℕ) = 193 + 2 from rfl, toList_set]; rfl
theorem getD_g : r.toList.getD 196 0 = r.g := by
  rw [show (196:ℕ) = 193 + 3 from rfl, toList_getD]; rfl
theorem upd_g : upd r.toList 196 φ = R9.toList {r with g := φ r.g} := by
  rw [upd, getD_g, show (196:ℕ) = 193 + 3 from rfl, toList_set]; rfl
theorem getD_e0 : r.toList.getD 197 0 = r.e0 := by
  rw [show (197:ℕ) = 193 + 4 from rfl, toList_getD]; rfl
theorem upd_e0 : upd r.toList 197 φ = R9.toList {r with e0 := φ r.e0} := by
  rw [upd, getD_e0, show (197:ℕ) = 193 + 4 from rfl, toList_set]; rfl
theorem getD_c : r.toList.getD 198 0 = r.c := by
  rw [show (198:ℕ) = 193 + 5 from rfl, toList_getD]; rfl
theorem upd_c : upd r.toList 198 φ = R9.toList {r with c := φ r.c} := by
  rw [upd, getD_c, show (198:ℕ) = 193 + 5 from rfl, toList_set]; rfl
theorem getD_d : r.toList.getD 199 0 = r.d := by
  rw [show (199:ℕ) = 193 + 6 from rfl, toList_getD]; rfl
theorem upd_d : upd r.toList 199 φ = R9.toList {r with d := φ r.d} := by
  rw [upd, getD_d, show (199:ℕ) = 193 + 6 from rfl, toList_set]; rfl
theorem getD_d0 : r.toList.getD 200 0 = r.d0 := by
  rw [show (200:ℕ) = 193 + 7 from rfl, toList_getD]; rfl
theorem upd_d0 : upd r.toList 200 φ = R9.toList {r with d0 := φ r.d0} := by
  rw [upd, getD_d0, show (200:ℕ) = 193 + 7 from rfl, toList_set]; rfl
theorem getD_z : r.toList.getD 201 0 = r.z := by
  rw [show (201:ℕ) = 193 + 8 from rfl, toList_getD]; rfl
theorem upd_z : upd r.toList 201 φ = R9.toList {r with z := φ r.z} := by
  rw [upd, getD_z, show (201:ℕ) = 193 + 8 from rfl, toList_set]; rfl

end Access

end BBRank.Markov140.F140
