import XuGap.OriginalShortRelativeDetBound851
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.Order
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexOrder
variable {ι:Type*}[Fintype ι][DecidableEq ι]
/- Positive real scaling of the same Hermitian target Gram. -/
omit [DecidableEq ι] in
theorem originalShortGramScale851 (A:Matrix ι ι ℂ)(h:A.PosSemidef)(r:ℝ)(hr:0≤r):
    ((r:ℂ)•A).PosSemidef:=by
  refine ⟨?_,?_⟩
  · change (((r:ℂ)•A)ᴴ)= (r:ℂ)•A
    rw [Matrix.conjTranspose_smul,h.isHermitian]
    simp
  · intro x
    rw [Matrix.smul_mulVec_assoc,dotProduct_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr hr) (h.2 x)
/-- The actual endpoint floor is preserved by the straight positive
segment, not by interpolating a gauge field or selecting a new band. -/
theorem originalShortGramConvexFloor851 (G H:Matrix ι ι ℂ)(κ t:ℝ)(ht:0≤t)(ht1:t≤1)
    (hG:(G-(κ:ℂ)•(1:Matrix ι ι ℂ)).PosSemidef)
    (hH:(H-(κ:ℂ)•(1:Matrix ι ι ℂ)).PosSemidef):
    (G+(t:ℂ)•(H-G)-(κ:ℂ)•(1:Matrix ι ι ℂ)).PosSemidef:=by
  have h1:=originalShortGramScale851 _ hG (1-t) (by linarith)
  have h2:=originalShortGramScale851 _ hH t ht
  have hh:=h1.add h2
  convert hh using 1
  ext i j
  simp [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]
  ring
/-- Strict floor implies positive determinant and a real log branch. -/
theorem originalShortGramFloorPos851 (A:Matrix ι ι ℂ)(κ:ℝ)(hκ:0<κ)
    (hA:(A-(κ:ℂ)•(1:Matrix ι ι ℂ)).PosSemidef):A.PosDef:=by
  have hI:((κ:ℂ)•(1:Matrix ι ι ℂ)).PosDef:=by
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.diagonal (fun _=>Complex.zero_lt_real.mpr hκ)
  have hh:=hI.add_posSemidef hA
  convert hh using 1
  abel
/-- Entry bound of the true inverse from the actual positive Gram
floor, by testing the actual inverse column against its equation.
No eigenvector alignment or arbitrary inverse. -/
theorem originalShortGramInverseEntry851 (A:Matrix ι ι ℂ)(κ:ℝ)(hκ:0<κ)
    (hA:(A-(κ:ℂ)•(1:Matrix ι ι ℂ)).PosSemidef)(i j:ι):
    ‖(A⁻¹) i j‖≤κ⁻¹:=by
  have hp:=originalShortGramFloorPos851 A κ hκ hA
  have hdet:IsUnit A.det:=hp.det_pos.ne'.isUnit
  let y:ι→ℂ:=fun k=>(A⁻¹) k j
  have hy:y=A⁻¹*ᵥ(Pi.single j (1:ℂ)):=by
    ext k
    simp [y,Matrix.mulVec_single_one]
  have he:A*ᵥy=Pi.single j (1:ℂ):=by
    rw [hy,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hdet,Matrix.one_mulVec]
  have hh:=hA.re_dotProduct_nonneg y
  change 0≤(dotProduct (star y) ((A-(κ:ℂ)•(1:Matrix ι ι ℂ))*ᵥy)).re at hh
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,he,dotProduct_sub,dotProduct_single_one,dotProduct_smul] at hh
  simp only [Complex.sub_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Pi.star_apply,Complex.star_def,Complex.conj_re] at hh
  have hnorm:(dotProduct (star y) y).re=∑ k,‖y k‖^2:=by
    unfold dotProduct
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.star_apply,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [hnorm] at hh
  let s:ℝ:=∑ k,‖y k‖^2
  have hs:0≤s:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hs_i (l:ι):‖y l‖^2≤s:=Finset.single_le_sum (f:=fun k=>‖y k‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ l)
  have hsy:κ*s≤‖y j‖:=by
    have hr: (y j).re≤‖y j‖:=(le_abs_self _).trans (Complex.abs_re_le_norm _)
    linarith only [hh,hr]
  have hsq: κ^2*s^2≤s:=by
    have hm:=mul_le_mul hsy hsy (mul_nonneg hκ.le hs) (norm_nonneg (y j))
    nlinarith only [hm,hs_i j]
  have hfinal:κ^2*s≤1:=by
    by_cases hn:s=0
    · simp [hn]
    · have hsp:0<s:=lt_of_le_of_ne hs (Ne.symm hn)
      have hk:= (mul_le_mul_right hsp).mp (show (κ^2*s)*s≤1*s by nlinarith only [hsq])
      exact hk
  have hsmall:κ^2*‖y i‖^2≤1:=(mul_le_mul_of_nonneg_left (hs_i i) (sq_nonneg κ)).trans hfinal
  have hu:κ*‖y i‖≤1:=by
    have hn:0≤κ*‖y i‖:=mul_nonneg hκ.le (norm_nonneg _)
    nlinarith only [hsmall,hn]
  change ‖(A⁻¹) i j‖≤κ⁻¹
  rw [←one_div κ]
  exact (le_div_iff₀ hκ).2 (by simpa [y,mul_comm] using hu)
#print axioms originalShortGramScale851
#print axioms originalShortGramConvexFloor851
#print axioms originalShortGramFloorPos851
#print axioms originalShortGramInverseEntry851
end
end XuGap.NativeSchwartz
