import XuGap.ActualFiniteBandUltralimitNativeOperatorAlgebra
import XuGap.ActualFiniteBandUltralimitStrong
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

def nativeOrbitMatrix (A : NativeBoundedMap S e) (u : ActualUltraPreHilbert U S e he)
    (i : ℕ) (x : FourMomentum) : ℂ :=
  ⟪S.U ((e i)⁻¹ • (-x)) (u.seq.val i), A.data i (S.U ((e i)⁻¹ • (-x)) (u.seq.val i))⟫_ℂ

def nativeActualOrbitMatrix (A : NativeBoundedMap S e) (u : ActualUltraPreHilbert U S e he)
    (x : FourMomentum) : ℂ :=
  ⟪scaledTranslation U S e he (-x) (embed U S e he u),
    A.limit U S e he (scaledTranslation U S e he (-x) (embed U S e he u))⟫_ℂ

theorem nativeOrbitMatrix_tendsto (A : NativeBoundedMap S e) (u : ActualUltraPreHilbert U S e he)
    (x : FourMomentum) :
    Tendsto (fun i => nativeOrbitMatrix U S e he A u i x) (U : Filter ℕ)
      (𝓝 (nativeActualOrbitMatrix U S e he A u x)) := by
  unfold nativeActualOrbitMatrix scaledTranslation NativeBoundedMap.limit
  rw [mapHilbert_embed,mapHilbert_embed,embed_inner]
  exact ActualBandSeq.tendsto_inner U _ _

theorem native_scaled_vector_lipschitz (hp : ∀ i, 0 < e i)
    (u : ActualUltraPreHilbert U S e he) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ) (x y : FourMomentum),
      ‖S.U ((e i)⁻¹ • x) (u.seq.val i)-S.U ((e i)⁻¹ • y) (u.seq.val i)‖ ≤ C*‖x-y‖ := by
  obtain ⟨L,C,hL,hu,hC⟩ := u.seq.property
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨4*L*C,by positivity,fun i x y => ?_⟩
  have hzero (z : FourMomentum) : ‖S.U ((e i)⁻¹ • z) (u.seq.val i)-u.seq.val i‖ ≤
      (4*L*C)*‖z‖ := by
    have heq : S.U ((e i)⁻¹ • z) (u.seq.val i)-u.seq.val i =
      (S.U ((e i)⁻¹ • z)*S.cut (e i*L)-S.cut (e i*L)) (u.seq.val i) := by
      rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,hu i]
    rw [heq]
    calc
      _ ≤ (4*L*‖z‖)*‖u.seq.val i‖ := (_ : H →L[ℂ] H).le_of_opNorm_le
        (S.actual_scaled_U_change (hp i) hL z) _
      _ ≤ (4*L*‖z‖)*C := mul_le_mul_of_nonneg_left (hC i) (by positivity)
      _ = _ := by ring
  have h1 : S.U ((e i)⁻¹ • y) (S.U ((e i)⁻¹ • (x-y)) (u.seq.val i)-u.seq.val i) =
      S.U ((e i)⁻¹ • x) (u.seq.val i)-S.U ((e i)⁻¹ • y) (u.seq.val i) := by
    rw [map_sub,← ContinuousLinearMap.mul_apply,← S.U_add,← smul_add,
      show y+(x-y)=x by abel]
  rw [← h1,S.unitary]
  exact hzero _

theorem nativeOrbitMatrix_bounds (hp : ∀ i, 0 < e i) (A : NativeBoundedMap S e)
    (u : ActualUltraPreHilbert U S e he) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
      (∀ i x, ‖nativeOrbitMatrix U S e he A u i x‖ ≤ M) ∧
      (∀ i x y, ‖nativeOrbitMatrix U S e he A u i x-nativeOrbitMatrix U S e he A u i y‖ ≤ L*dist x y) := by
  obtain ⟨B,C,hB,hu,hC⟩ := u.seq.property
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hA0 : 0 ≤ A.cost := (norm_nonneg _).trans (A.normBound 0)
  obtain ⟨K,hK,hLip⟩ := native_scaled_vector_lipschitz U S e he hp u
  refine ⟨2*A.cost*C*K,A.cost*C^2,by positivity,by positivity,?_,?_⟩
  · intro i x
    let a := S.U ((e i)⁻¹ • (-x)) (u.seq.val i)
    have ha : ‖a‖ ≤ C := by dsimp [a]; rw [S.unitary]; exact hC i
    change ‖⟪a,A.data i a⟫_ℂ‖ ≤ A.cost*C^2
    calc
      _ ≤ ‖a‖*‖A.data i a‖ := norm_inner_le_norm _ _
      _ ≤ C*(A.cost*C) := mul_le_mul ha
        (((A.data i).le_of_opNorm_le (A.normBound i) a).trans
          (mul_le_mul_of_nonneg_left ha hA0)) (norm_nonneg _) hC0
      _ = _ := by ring
  · intro i x y
    let a := S.U ((e i)⁻¹ • (-x)) (u.seq.val i)
    let b := S.U ((e i)⁻¹ • (-y)) (u.seq.val i)
    have ha : ‖a‖ ≤ C := by dsimp [a]; rw [S.unitary]; exact hC i
    have hb : ‖b‖ ≤ C := by dsimp [b]; rw [S.unitary]; exact hC i
    have hd : ‖a-b‖ ≤ K*dist x y := by
      rw [dist_eq_norm]
      have h := hLip i (-x) (-y)
      rw [show -x- -y = -(x-y) by abel,norm_neg] at h
      exact h
    change ‖⟪a,A.data i a⟫_ℂ-⟪b,A.data i b⟫_ℂ‖ ≤ _
    have heq : ⟪a,A.data i a⟫_ℂ-⟪b,A.data i b⟫_ℂ =
      ⟪a-b,A.data i a⟫_ℂ+⟪b,A.data i (a-b)⟫_ℂ := by
      rw [inner_sub_left,map_sub,inner_sub_right]
      abel
    rw [heq]
    calc
      _ ≤ ‖⟪a-b,A.data i a⟫_ℂ‖+‖⟪b,A.data i (a-b)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ (K*dist x y)*(A.cost*C)+C*(A.cost*(K*dist x y)) := by
        apply add_le_add
        · exact (norm_inner_le_norm _ _).trans (mul_le_mul hd
            (((A.data i).le_of_opNorm_le (A.normBound i) a).trans
                (mul_le_mul_of_nonneg_left ha hA0)) (norm_nonneg _) (by positivity))
        · exact (norm_inner_le_norm _ _).trans (mul_le_mul hb
            (((A.data i).le_of_opNorm_le (A.normBound i) (a-b)).trans
                (mul_le_mul_of_nonneg_left hd hA0)) (norm_nonneg _) hC0)
      _ = _ := by ring

#print axioms XuGap.ActualUltraPreHilbert.nativeOrbitMatrix_bounds
#print axioms XuGap.ActualUltraPreHilbert.nativeOrbitMatrix_tendsto
#print axioms XuGap.ActualUltraPreHilbert.native_scaled_vector_lipschitz


end ActualUltraPreHilbert
end XuGap
