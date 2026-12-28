import XuGap.ActualD01AllRankHeightEdge
import XuGap.ActualD01PhysicalHighBound
namespace XuGap.ActualD01AllRankHighEdge
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01SpectralProjection
open ActualD01PhysicalWindowSplit ActualD01AllRankHeightEdge ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open XuGap.OriginalMeasure.Occupied
variable {n:ℕ} [NeZero n]
/-- Positive-high reciprocal energy, defined equally on all rank strata. -/
def highReciprocal (U:Config n) (q:ℝ):Op n:=
  spec (energyFrame U) (fun i=>if q^2<energyEigen U i then (energyEigen U i)⁻¹ else 0)
omit [NeZero n] in
theorem real_spec_selfadjoint (V:Op n) (d:Slot n → ℝ):star (spec V d)=spec V d := by
  unfold spec
  have hdiag:star (Matrix.diagonal (fun i:Slot n=>(d i:ℂ)))=Matrix.diagonal (fun i:Slot n=>(d i:ℂ)):=by
    ext i j
    by_cases hij:i=j
    · subst j; simp [Matrix.star_eq_conjTranspose]
    · simp [Matrix.star_eq_conjTranspose,hij,Ne.symm hij]
  rw [star_mul,star_mul,star_star,hdiag,mul_assoc]
theorem high_reciprocal_energy (U:Config n) (q:ℝ):
    highReciprocal U q*inverseEnergy U=highProjection U q := by
  rw [energy_spectral U]
  unfold highReciprocal highProjection energyMask
  rw [spec_mul _ (energyFrame_unitary_left U)]
  apply congrArg (spec (energyFrame U))
  funext i
  by_cases hi:q^2<energyEigen U i
  · have hp:0<energyEigen U i:=lt_of_le_of_lt (sq_nonneg q) hi
    simp [Pi.mul_apply,hi,hp.ne']
  · simp [Pi.mul_apply,hi]
/-- Exact singular-safe matrix needed to right-preimage a high row. -/
def highPreimageMatrix (U:Config n) (q:ℝ):Op n:=highReciprocal U q*star (overlap U)
theorem high_preimage_matrix_right (U:Config n) (q:ℝ):
    highPreimageMatrix U q*overlap U=highProjection U q := by
  rw [highPreimageMatrix,mul_assoc]
  exact high_reciprocal_energy U q
theorem high_preimage_row_right (U:Config n) (q:ℝ) (h:Test (Slot n)):
    (h ᵥ* highPreimageMatrix U q) ᵥ*overlap U=h ᵥ* highProjection U q := by
  rw [Matrix.vecMul_vecMul,high_preimage_matrix_right]
/-- Genuine high-preimage norm bound even for D singular: BB† has spectrum high/λ. -/
theorem high_preimage_norm (U:Config n) (q:ℝ) (hq:0<q):
    ‖highPreimageMatrix U q‖≤q⁻¹ := by
  let R:=highReciprocal U q
  let B:=highPreimageMatrix U q
  let V:=energyFrame U
  let e:Slot n→ℝ:=fun i=>if q^2<energyEigen U i then (energyEigen U i)⁻¹ else 0
  have hR:star R=R:=real_spec_selfadjoint _ _
  have hs:B*star B=spec V e:=by
    unfold B highPreimageMatrix
    rw [star_mul,star_star]
    change R*star (overlap U)*(overlap U*star R)=_
    rw [hR,show R*star (overlap U)*(overlap U*R)=R*(star (overlap U)*overlap U)*R by noncomm_ring]
    change R*inverseEnergy U*R=_
    rw [high_reciprocal_energy]
    unfold highProjection energyMask R highReciprocal
    rw [spec_mul _ (energyFrame_unitary_left U)]
    apply congrArg (spec V)
    funext i
    by_cases hi:q^2<energyEigen U i <;> simp [Pi.mul_apply,e,hi]
  have hd:∀ i,‖(e i:ℂ)‖≤(q⁻¹)^2:=by
    intro i
    by_cases hi:q^2<energyEigen U i
    · have hp:0<energyEigen U i:=lt_of_le_of_lt (sq_nonneg q) hi
      simp only [e,if_pos hi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le)]
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hq) hi.le
    · simp [e,hi,sq_nonneg]
  have hV:‖V‖=1:=ActualU1MatrixSpectralU01.unitary_norm V (energyFrame_unitary_left U)
  have hdiag:‖Matrix.diagonal (fun i=>(e i:ℂ))‖≤(q⁻¹)^2:=
    ActualU1MatrixSpectralU01.diagonal_norm_le _ _ (sq_nonneg _) hd
  have hspec:‖spec V e‖≤(q⁻¹)^2:=by
    unfold spec
    calc
      _≤‖V*Matrix.diagonal (fun i=>(e i:ℂ))‖*‖star V‖:=norm_mul_le _ _
      _≤(‖V‖*(q⁻¹)^2)*‖star V‖:=mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdiag (norm_nonneg _))) (norm_nonneg _)
      _=_:=by rw [norm_star,hV,one_mul,mul_one]
  have he:=Matrix.l2_opNorm_conjTranspose_mul_self (star B)
  change ‖star (star B)*star B‖=‖star B‖*‖star B‖ at he
  rw [star_star,hs,norm_star] at he
  change ‖B‖≤q⁻¹
  nlinarith [norm_nonneg B,inv_nonneg.mpr hq.le]
theorem overlap_complement_contraction (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0):
    ‖1-overlap U‖≤1 := by
  let V:Op n:=chir*polarity (wilsonH U)
  have hV:star V*V=1:=by
    unfold V
    rw [star_mul,actual_chir_star,actual_polarity_star β U ha,
      mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul,actual_polarity_square β U ha]
  have hn:‖V‖=1:=ActualU1MatrixSpectralU01.unitary_norm V hV
  have he:(1-overlap U)=(1/2:ℂ) • (1-V):=by unfold overlap V; module
  rw [he,norm_smul]
  calc
    _≤‖(1/2:ℂ)‖*(‖(1:Op n)‖+‖V‖):=mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _=1:=by rw [norm_one,hn,show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.norm_real]; norm_num
/-- Actual centered high endpoint coefficient operator, no global inverse and no determinant division. -/
def highCenteredKernel (U:Config n) (q:ℝ):Op n:=
 highPreimageMatrix U q*(1-overlap U)
theorem all_rank_high_centered_norm (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0)
    (q:ℝ) (hq:0<q):‖highCenteredKernel U q‖≤q⁻¹ := by
  unfold highCenteredKernel
  calc
    _≤‖highPreimageMatrix U q‖*‖1-overlap U‖:=norm_mul_le _ _
    _≤q⁻¹*1:=mul_le_mul (high_preimage_norm U q hq) (overlap_complement_contraction β U ha)
        (norm_nonneg _) (inv_nonneg.mpr hq.le)
    _=_:=mul_one _
def highRemoval (U:Config n) (q:ℝ) (h:Test (Slot n)):Test (Slot n):=
  h ᵥ* (highCenteredKernel U q*charge)
theorem original_high_centered_removal (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0)
    (q:ℝ) (h:Test (Slot n)) (a:Bra (Slot n)):
    original U (centered charge (h ᵥ* highProjection U q) a)=
      -original U (remove (highRemoval U q h) a) := by
  have he:=annihilator ha (h ᵥ* highPreimageMatrix U q) a
  rw [high_preimage_row_right U q h,Matrix.vecMul_vecMul,←mul_assoc] at he
  exact he
theorem original_high_word_deletion (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0)
    (q:ℝ) (h:Test (Slot n)) (xs:List (Test (Slot n))):
    original U (centered charge (h ᵥ*highProjection U q) (centeredList xs))=
      -original U (edgeDeletedList (highRemoval U q h) xs) := by
  rw [original_high_centered_removal β U ha q h,remove_centered_list]
#print axioms real_spec_selfadjoint
#print axioms high_reciprocal_energy
#print axioms high_preimage_matrix_right
#print axioms high_preimage_row_right
#print axioms high_preimage_norm
#print axioms overlap_complement_contraction
#print axioms all_rank_high_centered_norm
#print axioms original_high_centered_removal
#print axioms original_high_word_deletion
end
end XuGap.ActualD01AllRankHighEdge
