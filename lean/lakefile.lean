import Lake
open Lake DSL

package "bb_ladder" where
  version := v!"0.1.0"
  keywords := #["math", "busy-beaver"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩
  ]

require "leanprover-community" / "mathlib"

@[default_target]
lean_lib «BBLadder» where

