import ActualOldRatioSameUsedFullBlockImageRegroup432
import ActualOldSignedRatioOriginalFullFiberMayerMove432

/-! Exact finite physical block image transport follows from
the COMPLETE original fiber exponents. It says nothing about
individual selected numbered ratio labels. Actual block bijection
preserves ordered physical chain and chosen Γ image; conjugation
is the same anti-linear coefficient operation as whole Fock.
Source only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {Label Label' Block Block' U U':Type}
  [DecidableEq Label][DecidableEq Label'][DecidableEq Block][DecidableEq Block']
variable (S:Finset Label)(q:Label→Block)(H:Finset Block)
variable (S':Finset Label')(q':Label'→Block')(H':Finset Block')
variable (e:H≃H')(p:U≃U')
variable (a:Label→U→ℂ)(a':Label'→U'→ℂ)
variable (anti:Bool)
def actualOldRatioPhysicalScalarMove432(x:ℂ):ℂ:=if anti then star x else x
local notation "σ"=>actualOldRatioPhysicalScalarMove432 anti
def actualOldRatioFullBlockExponent432 (b:Block)(z:U):ℂ:=
  ∑l∈actualOldRatioFiniteBlockFiber432 S q b,a l z

theorem actualOldRatioPhysicalScalarMoveMayer432(x:ℂ):
    Complex.exp(σ x)-1=σ (Complex.exp x-1):=by
  cases anti <;> simp [actualOldRatioPhysicalScalarMove432,Complex.exp_conj]

theorem actualOldRatioPhysicalFullBlockImageMove432
    (hA:∀(b:H) z,actualOldRatioFullBlockExponent432 S' q' a' (e b).val (p z)=
      σ (actualOldRatioFullBlockExponent432 S q a b.val z))(z:U):
    (∏b:H',(Complex.exp(actualOldRatioFullBlockExponent432 S' q' a' b.val (p z))-1))=
      σ (∏b:H,(Complex.exp(actualOldRatioFullBlockExponent432 S q a b.val z)-1)):=by
  classical
  rw [←Equiv.prod_comp e]
  simp_rw [hA,actualOldRatioPhysicalScalarMoveMayer432]
  cases anti <;> simp [actualOldRatioPhysicalScalarMove432,map_prod]

end
end Step17Source.Occupied.Marked
