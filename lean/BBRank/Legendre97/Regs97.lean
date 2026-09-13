import BBRank.Legendre97.Abstract97

/-!
# The 6 registers of the Legendre97 program, as a record -- GENERATED

`tools/gen_regs.py`. Field order is declaration order in the TMBuilder program; in the register
file the first-declared register is rightmost (index 201) and the last is at index 196.
-/

namespace BBRank.Legendre97.F97

open Multi Multi.Framework

structure R6 where
  cnt : ℕ
  w : ℕ
  d : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  deriving Repr, DecidableEq

/-- The dead prefix of the register file: 196 registers, all `0` but index 132. -/
def deadPrefix : List ℕ := List.replicate 132 0 ++ 1 :: List.replicate 63 0

@[simp] theorem deadPrefix_length : deadPrefix.length = 196 := by
  rw [deadPrefix, List.length_append, List.length_replicate, List.length_cons,
    List.length_replicate]

/-- The register file, first-declared register rightmost. -/
def R6.toList (r : R6) : List ℕ :=
  deadPrefix ++ [r.t, r.s, r.r, r.d, r.w, r.cnt]

@[simp] theorem R6.toList_length (r : R6) : r.toList.length = 202 := by
  rw [R6.toList, List.length_append, deadPrefix_length]; rfl

/-- "Nothing selected" is the file's length. -/
def NREG : ℕ := 202

section Access
variable (r : R6) (φ : ℕ → ℕ)

/-- Reading past the dead prefix. -/
theorem toList_getD (j : ℕ) :
    r.toList.getD (196 + j) 0 = [r.t, r.s, r.r, r.d, r.w, r.cnt].getD j 0 := by
  have h := getD_append_add deadPrefix [r.t, r.s, r.r, r.d, r.w, r.cnt] j
  rw [deadPrefix_length] at h
  exact h

/-- Writing past the dead prefix. -/
theorem toList_set (j : ℕ) (v : ℕ) :
    r.toList.set (196 + j) v
      = deadPrefix ++ [r.t, r.s, r.r, r.d, r.w, r.cnt].set j v := by
  have h := set_append_add deadPrefix [r.t, r.s, r.r, r.d, r.w, r.cnt] j v
  rw [deadPrefix_length] at h
  exact h

theorem getD_t : r.toList.getD 196 0 = r.t := by
  rw [show (196:ℕ) = 196 + 0 from rfl, toList_getD]; rfl
theorem upd_t : upd r.toList 196 φ = R6.toList {r with t := φ r.t} := by
  rw [upd, getD_t, show (196:ℕ) = 196 + 0 from rfl, toList_set]; rfl
theorem getD_s : r.toList.getD 197 0 = r.s := by
  rw [show (197:ℕ) = 196 + 1 from rfl, toList_getD]; rfl
theorem upd_s : upd r.toList 197 φ = R6.toList {r with s := φ r.s} := by
  rw [upd, getD_s, show (197:ℕ) = 196 + 1 from rfl, toList_set]; rfl
theorem getD_r : r.toList.getD 198 0 = r.r := by
  rw [show (198:ℕ) = 196 + 2 from rfl, toList_getD]; rfl
theorem upd_r : upd r.toList 198 φ = R6.toList {r with r := φ r.r} := by
  rw [upd, getD_r, show (198:ℕ) = 196 + 2 from rfl, toList_set]; rfl
theorem getD_d : r.toList.getD 199 0 = r.d := by
  rw [show (199:ℕ) = 196 + 3 from rfl, toList_getD]; rfl
theorem upd_d : upd r.toList 199 φ = R6.toList {r with d := φ r.d} := by
  rw [upd, getD_d, show (199:ℕ) = 196 + 3 from rfl, toList_set]; rfl
theorem getD_w : r.toList.getD 200 0 = r.w := by
  rw [show (200:ℕ) = 196 + 4 from rfl, toList_getD]; rfl
theorem upd_w : upd r.toList 200 φ = R6.toList {r with w := φ r.w} := by
  rw [upd, getD_w, show (200:ℕ) = 196 + 4 from rfl, toList_set]; rfl
theorem getD_cnt : r.toList.getD 201 0 = r.cnt := by
  rw [show (201:ℕ) = 196 + 5 from rfl, toList_getD]; rfl
theorem upd_cnt : upd r.toList 201 φ = R6.toList {r with cnt := φ r.cnt} := by
  rw [upd, getD_cnt, show (201:ℕ) = 196 + 5 from rfl, toList_set]; rfl

end Access

end BBRank.Legendre97.F97
