import Step05ActualNativeRectangularWeightedAdd432
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Exact Schur row/column bound for positive quadratic energy
and literal uniform lower-energy premise, no matrix dimension
factor. This is generic, for the same completed original Q0. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix BigOperators
variable {X I:Type}[PseudoMetricSpace X][Fintype I][DecidableEq I]

theorem rawTopNativeRectCapSpectralUpper432(a:I→X)(ρ:ℝ)(hρ:0≤ρ)(Q:Matrix I I ℝ)(B:ℝ)
    (hQ:Q.IsHermitian)(hB:rawTopNativeRectCap432 a a ρ Q B):
    (B•(1:Matrix I I ℝ)-Q).PosSemidef:=by
  have hUn:=rawTopNativeRectCapDowngrade432 a a ρ 0 hρ Q B hB
  have hR(i:I):∑j:I,|Q i j|≤B:=by simpa [rawTopNativeRectWeight432] using hUn.2.1 i
  have hC(j:I):∑i:I,|Q i j|≤B:=by simpa [rawTopNativeRectWeight432] using hUn.2.2 j
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (by unfold IsSelfAdjoint; simp)).sub hQ,?_⟩
  intro v
  have hpair(i j:I):v i*Q i j*v j≤|Q i j| *(v i^2+v j^2)/2:=by
    have h0:2*|v i| *|v j|≤v i^2+v j^2:=by nlinarith [sq_nonneg (|v i| -|v j|),sq_abs (v i),sq_abs (v j)]
    calc
      _≤|v i*Q i j*v j|:=le_abs_self _
      _=|Q i j| *(|v i| *|v j|):=by rw [abs_mul,abs_mul];ring
      _≤_:=by
        have h:=mul_le_mul_of_nonneg_left h0 (abs_nonneg (Q i j))
        nlinarith
  have hv:v⬝ᵥ(Q*ᵥv)≤B*∑i:I,v i^2:=by
    have he':v⬝ᵥ(Q*ᵥv)=∑i:I,∑j:I,v i*Q i j*v j:=by
      change (∑i:I,v i*(∑j:I,Q i j*v j))=_
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _=>by ring)
    rw [he']
    refine (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>by simpa only [mul_assoc] using hpair i j))).trans ?_
    have he:(∑i:I,∑j:I,|Q i j| *(v i^2+v j^2)/2)=
      ((∑i:I,(∑j:I,|Q i j|)*v i^2)+(∑j:I,(∑i:I,|Q i j|)*v j^2))/2:=by
      simp_rw [mul_add,add_div,Finset.sum_add_distrib,←Finset.sum_div]
      rw [show (∑i:I,∑j:I,|Q i j| *v j^2)=∑j:I,∑i:I,|Q i j| *v j^2 from Finset.sum_comm]
      simp_rw [←Finset.sum_mul]
    rw [he]
    have h1:∑i:I,(∑j:I,|Q i j|)*v i^2≤B*∑i:I,v i^2:=by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hR i) (sq_nonneg _))
    have h2:∑j:I,(∑i:I,|Q i j|)*v j^2≤B*∑j:I,v j^2:=by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _))
    linarith
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have he:v⬝ᵥv=∑i:I,v i^2:=by unfold dotProduct;simp_rw [pow_two]
  rw [he]
  linarith

theorem rawTopNativeEnergyUniformSpectralFloor432(Q:Matrix I I ℝ)(B:ℝ)
    (hQ:Q.IsHermitian)(hB:0<B)
    (hLower:∀v:I→ℝ,∑i:I,v i^2≤B*(v⬝ᵥ(Q*ᵥv))):
    (Q-B⁻¹•(1:Matrix I I ℝ)).PosSemidef:=by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hQ.sub (Matrix.isHermitian_one.smul (by unfold IsSelfAdjoint; simp)),?_⟩
  intro v
  have hh: B⁻¹*(∑i:I,v i^2)≤v⬝ᵥ(Q*ᵥv):=
    (inv_mul_le_iff₀ hB).2 (hLower v)
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have he:v⬝ᵥv=∑i:I,v i^2:=by unfold dotProduct;simp_rw [pow_two]
  rw [he]
  linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRectCapSpectralUpper432
#print axioms Step17Source.Occupied.Marked.rawTopNativeEnergyUniformSpectralFloor432
