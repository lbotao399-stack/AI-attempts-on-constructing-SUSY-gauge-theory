import SelectedSector.Transverse
import SelectedSector.ChargeSquare

/-! A null-translation kernel is read on all integer energy bands.
The union of the exceptional sets is still null. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]

theorem read_kills_iff (S : JointSpectrum H) {f : FourMomentum → ℂ}
    (hf : BoundedSymbol f) (x : H) : S.read f x = 0 ↔ ∀ᵐ p ∂S.μ x, f p = 0 := by
  letI := S.finite x
  obtain ⟨c,hc⟩ := hf.2
  have hi : Integrable (fun p => ‖f p‖^2) (S.μ x) := by
    apply (integrable_const (c^2)).mono' (hf.1.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc p) _
  rw [←norm_eq_zero,←sq_eq_zero_iff,S.square hf,integral_eq_zero_iff_of_nonneg
    (fun _ => sq_nonneg _) hi]
  simp only [EventuallyEq,Pi.zero_apply,sq_eq_zero_iff,norm_eq_zero]

theorem read_same (S : JointSpectrum H) {f g : FourMomentum → ℂ}
    (hf : BoundedSymbol f) (hg : BoundedSymbol g) (x : H)
    (h : f =ᵐ[S.μ x] g) : S.read f x = S.read g x := by
  have he := (read_kills_iff S (hf.diff hg) x).mpr (h.mono fun p hp => sub_eq_zero.mpr hp)
  rwa [S.sub hf hg,ContinuousLinearMap.sub_apply,sub_eq_zero] at he

theorem ray_plane (S : JointSpectrum H) (x : H) {u : WeylPair} (hu : u ≠ 0)
    (h : ∀ m : ℕ, S.rayMoment m u x = 0) :
    ∃ n : Spatial, ‖n‖ = 1 ∧ ∀ᵐ p ∂S.μ x, ⟪p.2,n⟫_ℝ = 0 := by
  obtain ⟨n,hn,hp⟩ := transverse_unit (splitPosition (spinRay u)).2
  have hr (m : ℕ) : ∀ᵐ p ∂S.μ x, raySymbol m u p = 0 := by
    rw [← read_kills_iff S (S.read_ray m u).1,(S.read_ray m u).2]
    exact h m
  refine ⟨n,hn,?_⟩
  filter_upwards [support_ae S x,ae_all_iff.2 hr] with p h₁ h₂
  obtain ⟨m,hm⟩ := exists_nat_gt p.1
  have he := h₂ m
  have hf := S.support_future p h₁
  rw [(S.ray_direction m u).2 p hf,energySymbol,if_pos hm.le,mul_one,
    Complex.ofReal_eq_zero] at he
  exact on_transverse p hu hf he hp

#print axioms XuGap.SelectedSector.read_kills_iff
#print axioms XuGap.SelectedSector.read_same
#print axioms XuGap.SelectedSector.ray_plane
end XuGap.SelectedSector
