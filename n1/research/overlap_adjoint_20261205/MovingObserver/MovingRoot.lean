import MovingPaths

/-! A closed spectral description of the full partial isometry.
A list of Gram eigencomponents may repeat or vanish. No selected frame
is part of the input. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open LinearMap
variable {n m : ℕ} (B : Fine n →ₗ[ℂ] Fine m)

theorem gram_piece (y : Fine m) {a : ℝ} (ha : 0 ≤ a)
    (he : B (adjoint B y) = ((a^2:ℝ):ℂ) • y) :
    normalized B (adjoint B y) = (a:ℂ) • y := by
  apply (gramBasis B).repr.injective
  apply PiLp.ext
  intro i
  have hi : B (adjoint B (gramBasis B i)) = (gramEnergy B i : ℂ) • gramBasis B i :=
    (gram_symmetric B).apply_eigenvectorBasis rfl i
  have hp : (gramEnergy B i:ℂ) * (gramBasis B).repr y i =
      ((a^2:ℝ):ℂ) * (gramBasis B).repr y i := by
    have hu := congrArg (fun v => ⟪gramBasis B i,v⟫_ℂ) he
    dsimp only at hu
    rw [← adjoint_inner_left,adjoint_inner_right,hi,inner_smul_left,Complex.conj_ofReal,
      inner_smul_right] at hu
    rw [OrthonormalBasis.repr_apply_apply]
    exact hu
  rw [normalized_coord,he,map_smul,map_smul,PiLp.smul_apply,PiLp.smul_apply,
    smul_eq_mul,smul_eq_mul]
  by_cases hz : (gramBasis B).repr y i = 0
  · simp [hz]
  have hg := Complex.ofReal_injective (mul_right_cancel₀ hz hp)
  rw [hg,Real.sqrt_sq ha]
  change ((a⁻¹ : ℝ):ℂ) * (((a^2:ℝ):ℂ) * _) = _
  have e : a⁻¹ * a^2 = a := by
    rcases ha.eq_or_lt with h|h
    · simp [← h]
    · rw [sq,← mul_assoc,inv_mul_cancel₀ h.ne',one_mul]
  rw [← mul_assoc,← Complex.ofReal_mul,e]

abbrev Components (m : ℕ) :=
  Fin (Module.finrank ℂ (Fine m)) → ℝ × Fine m

def Decomposition (B : Fine n →L[ℂ] Fine m) (x : Fine n)
    (u : Components m) : Prop :=
  (∀ i, 0 ≤ (u i).1 ∧ B (ContinuousLinearMap.adjoint B (u i).2) =
    (((u i).1^2:ℝ):ℂ) • (u i).2) ∧
  B x = B (ContinuousLinearMap.adjoint B (∑ i, (u i).2))

def combine (u : Components m) := ∑ i, ((u i).1:ℂ) • (u i).2

theorem decompose (x : Fine n) :
    ∃ u, Decomposition B.toContinuousLinearMap x u := by
  have hx : invisible B (x-invisible B x) = 0 := by
    rw [map_sub,invis_fix B _ (invis_zero B x),sub_self]
  obtain ⟨w,hw⟩ := output_witness B _ hx
  have hy : x-invisible B x = adjoint B w :=
    ext_inner_left ℂ (fun v => by rw [hw,adjoint_inner_right])
  let u : Components m := fun i =>
    (Real.sqrt (gramEnergy B i),(gramBasis B).repr w i • gramBasis B i)
  refine ⟨u,?_⟩
  unfold Decomposition
  rw [← adjoint_toContinuousLinearMap]
  constructor
  · intro i
    refine ⟨Real.sqrt_nonneg _,?_⟩
    have hi : B (adjoint B (gramBasis B i)) = (gramEnergy B i : ℂ) • gramBasis B i :=
      (gram_symmetric B).apply_eigenvectorBasis rfl i
    have hz : 0 ≤ gramEnergy B i := by rw [← gram_norm]; positivity
    change B (adjoint B ((gramBasis B).repr w i • gramBasis B i)) = _
    dsimp only [u]
    rw [map_smul,map_smul,hi,Real.sq_sqrt hz,smul_comm]
  · change B x = B (adjoint B (∑ i, (gramBasis B).repr w i • gramBasis B i))
    rw [(gramBasis B).sum_repr,← hy,map_sub,invis_zero,sub_zero]

theorem decomposition_value (x : Fine n) (u : Components m)
    (hu : Decomposition B.toContinuousLinearMap x u) :
    normalized B x = combine u := by
  unfold Decomposition at hu
  rw [← adjoint_toContinuousLinearMap] at hu
  have he : B (x-adjoint B (∑ i, (u i).2)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hu.2
  have h := (normalized_zero_iff B _).mpr he
  rw [map_sub,sub_eq_zero,map_sum,map_sum] at h
  exact h.trans (sum_congr rfl (fun i _ => gram_piece B _ (hu.1 i).1 (hu.1 i).2))

#print axioms XuGap.MovingObserver.gram_piece
#print axioms XuGap.MovingObserver.decompose
#print axioms XuGap.MovingObserver.decomposition_value

end XuGap.MovingObserver
