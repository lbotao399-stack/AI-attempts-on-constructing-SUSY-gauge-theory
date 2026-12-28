import XuGap.LorentzSupport

/-!
# Boosts and rotations preserve all energy-smooth vectors

The loss of two polynomial powers comes from summing *all* input
intervals. Only the forward cone and the spectral covariance enter.
-/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {g : FourMomentum → FourMomentum}

theorem JointSpectrum.future_zero (S : JointSpectrum H) {f : FourMomentum → ℂ}
    (hf : BoundedSymbol f) (h : ∀ p : FourMomentum, ‖p.2‖ ≤ p.1 → f p = 0) (v : H) :
    S.read f v = 0 := by
  have he : ∀ᵐ p ∂S.μ v, ‖p.2‖ ≤ p.1 := by
    rw [ae_iff]
    simpa only [not_le] using S.future v
  have hx : ‖S.read f v‖^2 = 0 := by
    rw [S.square hf]
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [he] with p hp
    simp [h p hp]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

variable {K : ℝ} (a : SpectralMotion S g)

def EnergyLipschitz (g : FourMomentum → FourMomentum) (K : ℝ) : Prop :=
  ∀ p : FourMomentum, ‖p.2‖ ≤ p.1 → (g p).1 ≤ K * p.1

theorem spatialTurn_lipschitz (R : Spatial ≃ₗᵢ[ℝ] Spatial) :
    EnergyLipschitz (spatialTurn R) 1 := by
  intro p _
  exact (one_mul _).symm.le

theorem rapidityMap_lipschitz {n : Spatial} (hn : ‖n‖ = 1) {u : ℝ} (hu : 0 < u) :
    EnergyLipschitz (rapidityMap n u) (u+u⁻¹) := by
  intro p hp
  have hb := abs_real_inner_le_norm p.2 n
  rw [hn,mul_one] at hb
  obtain ⟨hl,hr⟩ := abs_le.mp (hb.trans hp)
  change (u*(p.1 - ⟪p.2,n⟫_ℝ) + (p.1 + ⟪p.2,n⟫_ℝ) / u)/2 ≤ _
  rw [div_eq_mul_inv _ u]
  nlinarith [mul_le_mul_of_nonneg_left hl hu.le,
    mul_le_mul_of_nonneg_left hr (inv_pos.mpr hu).le]

theorem SpectralMotion.outside (hk : 0 ≤ K) (h : EnergyLipschitz g K)
    {j k : ℕ} (hkj : (1+K)*(1+(k:ℝ)) < 1+j) (v : H) :
    S.resolution.band j (a.W (S.resolution.band k v)) = 0 := by
  change S.read (sliceSymbol j) (a.W (S.read (sliceSymbol k) v)) = 0
  have hb : BoundedSymbol (sliceSymbol j ∘ g) :=
    ⟨(slice_bounded j).1.comp a.continuous.measurable,1,fun p => slice_unit j (g p)⟩
  rw [a.implement _ (slice_bounded j)]
  change a.W ((S.read (sliceSymbol j ∘ g) * S.read (sliceSymbol k)) v) = 0
  rw [← S.mul hb (slice_bounded k)]
  have hf : BoundedSymbol (fun p => sliceSymbol j (g p) * sliceSymbol k p) := by
    refine ⟨hb.1.mul (slice_bounded k).1,1,fun p => ?_⟩
    rw [norm_mul]
    exact mul_le_one₀ (slice_unit _ _) (norm_nonneg _) (slice_unit _ _)
  have h0 (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) :
      sliceSymbol j (g p) * sliceSymbol k p = 0 := by
    by_cases ha : p.1 ≤ (k:ℝ)+1
    · have hi := (h p hp).trans (mul_le_mul_of_nonneg_left ha hk)
      have h1 : (g p).1 ≤ j := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hj : j ≠ 0 := by
        intro hz
        rw [hz,Nat.cast_zero] at hkj
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      simp [sliceSymbol,hj,not_lt_of_ge h1]
    · simp [sliceSymbol,ha]
  exact (congrArg a.W (S.future_zero hf h0 v)).trans (map_zero _)

theorem SpectralMotion.weight (hk : 0 ≤ K) (h : EnergyLipschitz g K)
    (x : S.resolution.smooth) (m j k : ℕ) :
    (1+(j:ℝ))^m * ‖S.resolution.band j (a.W (S.resolution.band k x))‖ ≤
    (1+K)^m * ((1+(k:ℝ))^m * ‖S.resolution.band k x‖) := by
  rcases le_or_gt (1+(j:ℝ)) ((1+K)*(1+(k:ℝ))) with hj | hj
  · rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) hj m) ?_ (norm_nonneg _) (by positivity)
    simpa only [one_mul, LinearIsometryEquiv.norm_map] using
      (S.resolution.band j).le_of_opNorm_le (S.resolution.contract j) (a.W (S.resolution.band k x))
  · rw [a.outside hk h hj,norm_zero,mul_zero]
    positivity

theorem SpectralMotion.smooth (hk : 0 ≤ K) (h : EnergyLipschitz g K)
    (x : S.resolution.smooth) : a.W x ∈ S.resolution.smooth := by
  intro m
  refine ⟨(1+K)^m * (2*S.resolution.pieces.p (m+2) x),fun j => ?_⟩
  have ht := (S.resolution.band j).continuous.continuousAt.tendsto.comp
    (a.W.continuous.continuousAt.tendsto.comp (S.resolution.exhaustive x))
  apply le_of_tendsto (ht.norm.const_mul ((1+(j:ℝ))^m))
  filter_upwards with n
  simp only [Function.comp_apply,map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :
    0 ≤ (1+(j:ℝ))^m)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun k _ => a.weight hk h x m j k)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (S.resolution.pieces.weight_sum m n x) (by positivity)

#print axioms XuGap.JointSpectrum.future_zero
#print axioms XuGap.spatialTurn_lipschitz
#print axioms XuGap.rapidityMap_lipschitz
#print axioms XuGap.SpectralMotion.outside
#print axioms XuGap.SpectralMotion.weight
#print axioms XuGap.SpectralMotion.smooth

end XuGap
