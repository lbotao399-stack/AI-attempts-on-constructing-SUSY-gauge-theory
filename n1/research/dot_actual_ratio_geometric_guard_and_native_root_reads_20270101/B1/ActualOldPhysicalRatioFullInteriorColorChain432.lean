import ActualOldPhysicalSelectedRatioColorMayerMove432

/-! Literal quadratic ratio labels retain two INTERIOR
physical color-bearing coordinate indices (i,j,x,l).
This finite 3^4 contraction is the needed algebra once
the actual full native chain coefficient has the registered
three adjacent physical matrices. Endpoint-only color
regroup is not a per-label identity of the original
RatioLabel. Full original support/selection/subset
equivalence still required. Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open Matrix
open scoped Matrix BigOperators
noncomputable section
local notation "I"=>Fin 3
local notation "Mat"=>Matrix I I ℝ

theorem actualOldFullRatioInteriorChainMatrix432
    (O0 O1 O2 O3:Mat)(h1:O1.transpose*O1=1)(h2:O2.transpose*O2=1)
    (A B C:Mat):
    (O0*A*O1.transpose)*(O1*B*O2.transpose)*(O2*C*O3.transpose)=
      O0*(A*B*C)*O3.transpose:=by
  calc
    _=O0*A*(O1.transpose*O1)*B*(O2.transpose*O2)*C*O3.transpose:=by noncomm_ring
    _=_:=by rw [h1,h2];simp [Matrix.mul_assoc]

def actualOldFullRatioInteriorChainTerm432(A B C:Mat)(z w:I→ℝ)(a:I×I×I×I):ℝ:=
  z a.1*A a.1 a.2.2.1*B a.2.2.1 a.2.2.2*C a.2.2.2 a.2.1*w a.2.1

theorem actualOldFullRatioInteriorChainSum432(A B C:Mat)(z w:I→ℝ):
    (∑a:I×I×I×I,actualOldFullRatioInteriorChainTerm432 A B C z w a)=
      ∑i:I,∑j:I,(A*B*C) i j*z i*w j:=by
  simp [actualOldFullRatioInteriorChainTerm432,Fintype.sum_prod_type,Matrix.mul_apply,
    Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

theorem actualOldFullRatioInteriorChainMove432
    (O0 O1 O2 O3:Mat)(h0:O0.transpose*O0=1)(h1:O1.transpose*O1=1)
    (h2:O2.transpose*O2=1)(h3:O3.transpose*O3=1)
    (A B C:Mat)(z w:I→ℝ):
    (∑a:I×I×I×I,actualOldFullRatioInteriorChainTerm432
      (O0*A*O1.transpose) (O1*B*O2.transpose) (O2*C*O3.transpose)
      (O0*ᵥz) (O3*ᵥw) a)=
      ∑a:I×I×I×I,actualOldFullRatioInteriorChainTerm432 A B C z w a:=by
  rw [actualOldFullRatioInteriorChainSum432,actualOldFullRatioInteriorChainSum432,
    actualOldFullRatioInteriorChainMatrix432 O0 O1 O2 O3 h1 h2 A B C]
  exact actualOldPhysicalRatioOrderedPairColorSum432 O0 O3 h0 h3 (A*B*C) z w

/-- All original 81 numbered color combinations, not just
the nine endpoint combinations. Fixed physical interior
links can repeat, but each original color/occurrence still
appears once. Anti-linear prefactor is conjugated. -/
theorem actualOldFullRatioInteriorChainMayerMove432
    (O0 O1 O2 O3:Mat)(h0:O0.transpose*O0=1)(h1:O1.transpose*O1=1)
    (h2:O2.transpose*O2=1)(h3:O3.transpose*O3=1)
    (A B C:Mat)(z w:I→ℝ)(κ:ℂ):
    actualOldNonemptyMayerSubset432 (Finset.univ:Finset (I×I×I×I))
      (fun a=>Complex.exp (κ*actualOldFullRatioInteriorChainTerm432
        (O0*A*O1.transpose) (O1*B*O2.transpose) (O2*C*O3.transpose)
        (O0*ᵥz) (O3*ᵥw) a)-1)=
    actualOldNonemptyMayerSubset432 (Finset.univ:Finset (I×I×I×I))
      (fun a=>Complex.exp (κ*actualOldFullRatioInteriorChainTerm432 A B C z w a)-1):=by
  apply actualOldMayerProperMovedBlock432
  simp only [←Finset.mul_sum]
  congr 1
  exact_mod_cast actualOldFullRatioInteriorChainMove432 O0 O1 O2 O3 h0 h1 h2 h3 A B C z w

theorem actualOldFullRatioInteriorChainMayerAnti432
    (O0 O1 O2 O3:Mat)(h0:O0.transpose*O0=1)(h1:O1.transpose*O1=1)
    (h2:O2.transpose*O2=1)(h3:O3.transpose*O3=1)
    (A B C:Mat)(z w:I→ℝ)(κ:ℂ):
    actualOldNonemptyMayerSubset432 (Finset.univ:Finset (I×I×I×I))
      (fun a=>Complex.exp (star κ*actualOldFullRatioInteriorChainTerm432
        (O0*A*O1.transpose) (O1*B*O2.transpose) (O2*C*O3.transpose)
        (O0*ᵥz) (O3*ᵥw) a)-1)=
    star(actualOldNonemptyMayerSubset432 (Finset.univ:Finset (I×I×I×I))
      (fun a=>Complex.exp (κ*actualOldFullRatioInteriorChainTerm432 A B C z w a)-1)):=by
  apply actualOldMayerAntiMovedBlock432
  simp only [map_sum,map_mul,Complex.conj_ofReal,←Finset.mul_sum]
  congr 1
  exact_mod_cast actualOldFullRatioInteriorChainMove432 O0 O1 O2 O3 h0 h1 h2 h3 A B C z w

end
end XuGap.ActualGeneratedComponentIntegrated851
