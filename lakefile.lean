import Lake
open Lake DSL

package teorema_209_phase191_signed where
  leanOptions := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema209Phase191Signed where
  roots := #[`Teorema209Phase191Signed]

lean_lib Teorema209Phase191SignedVerificado where
  roots := #[`Teorema209Phase191SignedVerificado]
