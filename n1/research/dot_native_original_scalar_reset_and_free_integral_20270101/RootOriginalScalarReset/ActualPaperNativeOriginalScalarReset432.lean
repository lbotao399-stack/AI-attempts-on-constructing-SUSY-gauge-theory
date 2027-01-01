import YM.CF.Scree.Tune
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The original native GramM scalar reset on an arbitrary actual field,
not only the rooted flat launch. The only modified coordinate is v.
The partition and any fixed linear marked read scale by exactly the
same scalar; no U-dependent masked scalar is moved into v. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Side}

def actualPaperNativeOriginalScalarReset432(R:GramM n)(z:ℂ):GramM n:={R with v:=R.v+z}

theorem actualPaperNativeOriginalResetBoard432(R:GramM n)(z:ℂ)(V:Orbit n):
    (actualPaperNativeOriginalScalarReset432 R z).board V=R.board V:=rfl

theorem actualPaperNativeOriginalResetBeta432(R:GramM n)(z:ℂ)(A:Loom n)(V:Orbit n):
    (actualPaperNativeOriginalScalarReset432 R z).betaL A V=R.betaL A V+z:=by
  unfold GramM.betaL GramM.H0 actualPaperNativeOriginalScalarReset432
  dsimp only
  ring

theorem actualPaperNativeOriginalResetAdd432(R:GramM n)(z w:ℂ):
    actualPaperNativeOriginalScalarReset432 (actualPaperNativeOriginalScalarReset432 R z) w=
    actualPaperNativeOriginalScalarReset432 R (z+w):=by
  cases R
  simp [actualPaperNativeOriginalScalarReset432,add_assoc]

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "N" => CSide m B

theorem actualPaperNativeOriginalResetDen432(R:GramM N)(z:ℂ)(P:Grasp Y B e)(A:Loom N)(V:Orbit N):
    denZ (actualPaperNativeOriginalScalarReset432 R z) P A V=
      Complex.exp z • denZ R P A V:=by
  unfold denZ
  rw [actualPaperNativeOriginalResetBeta432,actualPaperNativeOriginalResetBoard432,Complex.exp_add]
  change (Complex.exp (R.betaL A V)*Complex.exp z) • _=Complex.exp z • (Complex.exp (R.betaL A V) • _)
  rw [smul_smul,mul_comm (Complex.exp (R.betaL A V))]
  rfl

theorem actualPaperNativeOriginalResetPartition432(R:GramM N)(z:ℂ)(P:Grasp Y B e)(A:Loom N):
    partitionZ (actualPaperNativeOriginalScalarReset432 R z) P A=Complex.exp z*partitionZ R P A:=by
  unfold partitionZ
  simp_rw [actualPaperNativeOriginalResetDen432,inner_smul_right]
  exact integral_const_mul _ _

/-- A fixed actual linear marked reader evaluated on the same original
DenZ, on the same integration law. No positivity or nonzero denominator
is asserted; normalization is exact also for Lean's totalized division. -/
def actualPaperNativeOriginalLinearMarked432(R:GramM N)(P:Grasp Y B e)(A:Loom N)
    (f:Orbit N→Phys N→L[ℂ]ℂ):ℂ:=
  ∫ V:Orbit N,f V (denZ R P A V) ∂city N

theorem actualPaperNativeOriginalResetMarked432(R:GramM N)(z:ℂ)(P:Grasp Y B e)(A:Loom N)
    (f:Orbit N→Phys N→L[ℂ]ℂ):
    actualPaperNativeOriginalLinearMarked432 (actualPaperNativeOriginalScalarReset432 R z) P A f=
      Complex.exp z*actualPaperNativeOriginalLinearMarked432 R P A f:=by
  unfold actualPaperNativeOriginalLinearMarked432
  simp_rw [actualPaperNativeOriginalResetDen432,map_smul,smul_eq_mul]
  exact integral_const_mul _ _

theorem actualPaperNativeOriginalResetRatio432(R:GramM N)(z:ℂ)(P:Grasp Y B e)(A:Loom N)
    (f:Orbit N→Phys N→L[ℂ]ℂ):
    actualPaperNativeOriginalLinearMarked432 (actualPaperNativeOriginalScalarReset432 R z) P A f/
      partitionZ (actualPaperNativeOriginalScalarReset432 R z) P A=
      actualPaperNativeOriginalLinearMarked432 R P A f/partitionZ R P A:=by
  rw [actualPaperNativeOriginalResetMarked432,actualPaperNativeOriginalResetPartition432]
  exact mul_div_mul_left _ _ (Complex.exp_ne_zero z)

end
end Paper
#print axioms Paper.actualPaperNativeOriginalResetBoard432
#print axioms Paper.actualPaperNativeOriginalResetBeta432
#print axioms Paper.actualPaperNativeOriginalResetAdd432
#print axioms Paper.actualPaperNativeOriginalResetDen432
#print axioms Paper.actualPaperNativeOriginalResetPartition432
#print axioms Paper.actualPaperNativeOriginalResetMarked432
#print axioms Paper.actualPaperNativeOriginalResetRatio432
