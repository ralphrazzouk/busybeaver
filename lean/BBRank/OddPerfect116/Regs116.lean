import BBRank.OddPerfect116.Abstract116

/-!
# The 7 registers of the OddPerfect116 program, as a record -- GENERATED

`tools/gen_regs.py`. Field order is declaration order in the TMBuilder program; in the register
file the first-declared register is rightmost (index 201) and the last is at index 195.
-/

namespace BBRank.OddPerfect116.F116

open Multi Multi.Framework

structure R7 where
  n : ℕ
  sm : ℕ
  d : ℕ
  c : ℕ
  r : ℕ
  fl : ℕ
  s : ℕ
  deriving Repr, DecidableEq

/-- The dead prefix of the register file: 195 registers, all `0` but index 132. -/
def deadPrefix : List ℕ := List.replicate 132 0 ++ 1 :: List.replicate 62 0

@[simp] theorem deadPrefix_length : deadPrefix.length = 195 := by
  rw [deadPrefix, List.length_append, List.length_replicate, List.length_cons,
    List.length_replicate]

/-- The register file, first-declared register rightmost. -/
def R7.toList (r : R7) : List ℕ :=
  deadPrefix ++ [r.s, r.fl, r.r, r.c, r.d, r.sm, r.n]

@[simp] theorem R7.toList_length (r : R7) : r.toList.length = 202 := by
  rw [R7.toList, List.length_append, deadPrefix_length]; rfl

/-- "Nothing selected" is the file's length. -/
def NREG : ℕ := 202

section Access
variable (r : R7) (φ : ℕ → ℕ)

/-- Reading past the dead prefix. -/
theorem toList_getD (j : ℕ) :
    r.toList.getD (195 + j) 0 = [r.s, r.fl, r.r, r.c, r.d, r.sm, r.n].getD j 0 := by
  have h := getD_append_add deadPrefix [r.s, r.fl, r.r, r.c, r.d, r.sm, r.n] j
  rw [deadPrefix_length] at h
  exact h

/-- Writing past the dead prefix. -/
theorem toList_set (j : ℕ) (v : ℕ) :
    r.toList.set (195 + j) v
      = deadPrefix ++ [r.s, r.fl, r.r, r.c, r.d, r.sm, r.n].set j v := by
  have h := set_append_add deadPrefix [r.s, r.fl, r.r, r.c, r.d, r.sm, r.n] j v
  rw [deadPrefix_length] at h
  exact h

theorem getD_s : r.toList.getD 195 0 = r.s := by
  rw [show (195:ℕ) = 195 + 0 from rfl, toList_getD]; rfl
theorem upd_s : upd r.toList 195 φ = R7.toList {r with s := φ r.s} := by
  rw [upd, getD_s, show (195:ℕ) = 195 + 0 from rfl, toList_set]; rfl
theorem getD_fl : r.toList.getD 196 0 = r.fl := by
  rw [show (196:ℕ) = 195 + 1 from rfl, toList_getD]; rfl
theorem upd_fl : upd r.toList 196 φ = R7.toList {r with fl := φ r.fl} := by
  rw [upd, getD_fl, show (196:ℕ) = 195 + 1 from rfl, toList_set]; rfl
theorem getD_r : r.toList.getD 197 0 = r.r := by
  rw [show (197:ℕ) = 195 + 2 from rfl, toList_getD]; rfl
theorem upd_r : upd r.toList 197 φ = R7.toList {r with r := φ r.r} := by
  rw [upd, getD_r, show (197:ℕ) = 195 + 2 from rfl, toList_set]; rfl
theorem getD_c : r.toList.getD 198 0 = r.c := by
  rw [show (198:ℕ) = 195 + 3 from rfl, toList_getD]; rfl
theorem upd_c : upd r.toList 198 φ = R7.toList {r with c := φ r.c} := by
  rw [upd, getD_c, show (198:ℕ) = 195 + 3 from rfl, toList_set]; rfl
theorem getD_d : r.toList.getD 199 0 = r.d := by
  rw [show (199:ℕ) = 195 + 4 from rfl, toList_getD]; rfl
theorem upd_d : upd r.toList 199 φ = R7.toList {r with d := φ r.d} := by
  rw [upd, getD_d, show (199:ℕ) = 195 + 4 from rfl, toList_set]; rfl
theorem getD_sm : r.toList.getD 200 0 = r.sm := by
  rw [show (200:ℕ) = 195 + 5 from rfl, toList_getD]; rfl
theorem upd_sm : upd r.toList 200 φ = R7.toList {r with sm := φ r.sm} := by
  rw [upd, getD_sm, show (200:ℕ) = 195 + 5 from rfl, toList_set]; rfl
theorem getD_n : r.toList.getD 201 0 = r.n := by
  rw [show (201:ℕ) = 195 + 6 from rfl, toList_getD]; rfl
theorem upd_n : upd r.toList 201 φ = R7.toList {r with n := φ r.n} := by
  rw [upd, getD_n, show (201:ℕ) = 195 + 6 from rfl, toList_set]; rfl

end Access

end BBRank.OddPerfect116.F116
