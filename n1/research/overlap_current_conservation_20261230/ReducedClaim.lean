import BalanceAdditional
import OneClaim

/-!
# Conditional assembly for the same theory and vacuum
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

def Supply : Prop :=
  ∀ {T : Theory}, Seed T → Data T → Additional T → OneWard T → SYM T

def ReducedGap : Prop :=
  ∀ {T : Theory}, Seed T → Data T → Additional T → OneWard T → GoT.MassGap T

#print axioms CurrentBalance.Supply
#print axioms CurrentBalance.ReducedGap
end CurrentBalance
