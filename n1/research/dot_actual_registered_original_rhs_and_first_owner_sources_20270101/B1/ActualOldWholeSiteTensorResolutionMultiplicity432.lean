import ActualOldWholeSiteTensorDecorationResolution432

/-! Complete physical site tensor multiplicity on the actual
signed basis, not an invented independent source owner.
Every canonical noncollision basis with a fixed site
multiplicity function gives exactly the product of local
leg factorials coordinate resolutions. Source-only. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "Slot0"=>SignedSlot (Slot n)
local notation "Ssite"=>SignedSlot (Site n)
variable [DecidableEq Slot0][Fintype Ssite]

def actualOldSignedSiteBasisFiber432 (A:Finset Slot0)(s:Ssite):Finset Slot0:=
  A.filter (fun a=>actualOldSignedSite432 a=s)

def actualOldSignedSiteBasisMultiplicity432(A:Finset Slot0)(s:Ssite):ℕ:=
  (actualOldSignedSiteBasisFiber432 A s).card

/-- Fixed true whole-site multiplicities of one selected
numbered input exterior tensor. No distinct E or K owner
is identified by this local grouping. -/
variable (m:Ssite→ℕ)
def ActualOldTensorBasis432:= {A:Finset Slot0//∀s,actualOldSignedSiteBasisMultiplicity432 A s=m s}

variable (A:ActualOldTensorBasis432 m)

/-- Actual numbered tensor legs in each signed-site fiber.
A complete noncolliding spin/color resolution is a bijection
onto the SAME actual basis fiber. Leg order at a same-site
fiber is independent of spin/color choice. -/
def ActualOldTensorResolution432:Type:=
  ∀s:Ssite,Fin (m s)≃↥(actualOldSignedSiteBasisFiber432 A.val s)

def actualOldTensorBaseResolution432(s:Ssite):
    Fin (m s)≃↥(actualOldSignedSiteBasisFiber432 A.val s):=
  Fintype.equivOfCardEq (by simpa [actualOldSignedSiteBasisMultiplicity432] using (A.property s).symm)

/-- Exact all possible physical resolutions indexed by true
within-site leg permutations, not permutations between
different signed physical sites. -/
def actualOldTensorResolutionEquiv432:
    (∀s:Ssite,Equiv.Perm (Fin (m s)))≃ActualOldTensorResolution432 m A where
  toFun f s:=(f s).trans (actualOldTensorBaseResolution432 m A s)
  invFun f s:=(f s).trans (actualOldTensorBaseResolution432 m A s).symm
  left_inv f:=by
    funext s
    ext i
    simp
  right_inv f:=by
    funext s
    ext i
    simp

local instance : Fintype (ActualOldTensorResolution432 m A):=
  Fintype.ofEquiv _ (actualOldTensorResolutionEquiv432 m A)

-- Exact product of true local factorial multiplicities.
theorem actualOldTensorResolutionCard432:
    Fintype.card (ActualOldTensorResolution432 m A)=∏s:Ssite,(m s)!:=by
  rw [←Fintype.card_congr (actualOldTensorResolutionEquiv432 m A)]
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro s _
  simp [Fintype.card_perm]

theorem actualOldTensorResolution_price432(c:ℝ):
    (∑r:ActualOldTensorResolution432 m A,c)=
      (∏s:Ssite,((m s)!:ℝ))*c:=by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,actualOldTensorResolutionCard432]
  push_cast
  rfl

/-- Signed physical tensor coordinate times its actual wedge
orientation. The numerical sign receipt is the original
antisymmetric sort sign; modulus one, sign square one.
There is NO additional old exponential factorial here. -/
theorem actualOldTensorResolution_signedReconstruct432
    (c:ℂ)(sgn:ActualOldTensorResolution432 m A→ℂ)(hs:∀r,sgn r*sgn r=1):
    ((∏s:Ssite,((m s)!:ℂ))⁻¹)*
      (∑r:ActualOldTensorResolution432 m A,(sgn r*c)*sgn r)=c:=by
  have hn:(∏s:Ssite,((m s)!:ℂ))≠0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    exact_mod_cast Nat.factorial_ne_zero (m s)
  have hc:∀r:ActualOldTensorResolution432 m A,(sgn r*c)*sgn r=c:=by
    intro r
    calc
      (sgn r*c)*sgn r=(sgn r*sgn r)*c:=by ring
      _=c:=by rw [hs r,one_mul]
  simp_rw [hc]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,actualOldTensorResolutionCard432]
  push_cast
  rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem actualOldTensorResolution_positiveReconstruct432
    (c:ℝ)(h0:0≤c)(sgn:ActualOldTensorResolution432 m A→ℂ)(hs:∀r,‖sgn r‖=1):
    ((∏s:Ssite,((m s)!:ℝ))⁻¹)*
      (∑r:ActualOldTensorResolution432 m A,‖sgn r‖*c)=c:=by
  have hn:(∏s:Ssite,((m s)!:ℝ))≠0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    exact_mod_cast Nat.factorial_ne_zero (m s)
  simp_rw [hs,one_mul]
  rw [actualOldTensorResolution_price432,←mul_assoc,inv_mul_cancel₀ hn,one_mul]

end
end Step17Source.Occupied.Marked
