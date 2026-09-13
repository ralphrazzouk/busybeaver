import BBRank.WeakCollatz.Abstract101

/-!
# The 5 registers of the WeakCollatz program, as a record -- GENERATED

`tools/gen_regs.py`. Field order is declaration order in the TMBuilder program; in the register
file the first-declared register is rightmost (index 201) and the last is at index 197.
-/

namespace BBRank.WeakCollatz.F101

open Multi Multi.Framework

structure R5 where
  n : ℕ
  ck : ℕ
  v : ℕ
  t : ℕ
  s : ℕ
  deriving Repr, DecidableEq

/-- The dead prefix of the register file: 197 registers, all `0` but index 132. -/
def deadPrefix : List ℕ := List.replicate 132 0 ++ 1 :: List.replicate 64 0

@[simp] theorem deadPrefix_length : deadPrefix.length = 197 := by
  rw [deadPrefix, List.length_append, List.length_replicate, List.length_cons,
    List.length_replicate]

/-- The register file, first-declared register rightmost. -/
def R5.toList (r : R5) : List ℕ :=
  deadPrefix ++ [r.s, r.t, r.v, r.ck, r.n]

@[simp] theorem R5.toList_length (r : R5) : r.toList.length = 202 := by
  rw [R5.toList, List.length_append, deadPrefix_length]; rfl

/-- "Nothing selected" is the file's length. -/
def NREG : ℕ := 202

section Access
variable (r : R5) (φ : ℕ → ℕ)

/-- Reading past the dead prefix. -/
theorem toList_getD (j : ℕ) :
    r.toList.getD (197 + j) 0 = [r.s, r.t, r.v, r.ck, r.n].getD j 0 := by
  have h := getD_append_add deadPrefix [r.s, r.t, r.v, r.ck, r.n] j
  rw [deadPrefix_length] at h
  exact h

/-- Writing past the dead prefix. -/
theorem toList_set (j : ℕ) (v : ℕ) :
    r.toList.set (197 + j) v
      = deadPrefix ++ [r.s, r.t, r.v, r.ck, r.n].set j v := by
  have h := set_append_add deadPrefix [r.s, r.t, r.v, r.ck, r.n] j v
  rw [deadPrefix_length] at h
  exact h

theorem getD_s : r.toList.getD 197 0 = r.s := by
  rw [show (197:ℕ) = 197 + 0 from rfl, toList_getD]; rfl
theorem upd_s : upd r.toList 197 φ = R5.toList {r with s := φ r.s} := by
  rw [upd, getD_s, show (197:ℕ) = 197 + 0 from rfl, toList_set]; rfl
theorem getD_t : r.toList.getD 198 0 = r.t := by
  rw [show (198:ℕ) = 197 + 1 from rfl, toList_getD]; rfl
theorem upd_t : upd r.toList 198 φ = R5.toList {r with t := φ r.t} := by
  rw [upd, getD_t, show (198:ℕ) = 197 + 1 from rfl, toList_set]; rfl
theorem getD_v : r.toList.getD 199 0 = r.v := by
  rw [show (199:ℕ) = 197 + 2 from rfl, toList_getD]; rfl
theorem upd_v : upd r.toList 199 φ = R5.toList {r with v := φ r.v} := by
  rw [upd, getD_v, show (199:ℕ) = 197 + 2 from rfl, toList_set]; rfl
theorem getD_ck : r.toList.getD 200 0 = r.ck := by
  rw [show (200:ℕ) = 197 + 3 from rfl, toList_getD]; rfl
theorem upd_ck : upd r.toList 200 φ = R5.toList {r with ck := φ r.ck} := by
  rw [upd, getD_ck, show (200:ℕ) = 197 + 3 from rfl, toList_set]; rfl
theorem getD_n : r.toList.getD 201 0 = r.n := by
  rw [show (201:ℕ) = 197 + 4 from rfl, toList_getD]; rfl
theorem upd_n : upd r.toList 201 φ = R5.toList {r with n := φ r.n} := by
  rw [upd, getD_n, show (201:ℕ) = 197 + 4 from rfl, toList_set]; rfl

end Access

end BBRank.WeakCollatz.F101
