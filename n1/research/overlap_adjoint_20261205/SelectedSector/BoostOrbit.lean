import SelectedSector.BoostEvent
import Mathlib.Data.Real.Cardinality

/-! The continuous orbit of one vector cannot contain uncountably
many points at a fixed positive mutual distance. No continuity of
the choice of group elements realizing the boosts is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]

omit [InnerProductSpace ℂ H] [Group L] in
theorem orbit_bound [TopologicalSpace.SeparableSpace L] (v : L → H) (hv : Continuous v)
    (g : ℝ → L) (d : ℝ) (h : ∀ s t, s ≠ t → d ≤ dist (v (g s)) (v (g t))) : d ≤ 0 := by
  by_contra! hd
  let U := fun t => v ⁻¹' Metric.ball (v (g t)) (d / 2)
  have hdj : Pairwise (fun s t => Disjoint (U s) (U t)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro l hl hk
    have h₁ : dist (v l) (v (g s)) < d / 2 := hl
    have h₂ : dist (v l) (v (g t)) < d / 2 := hk
    rw [dist_comm] at h₁
    linarith [h s t hst,dist_triangle (v (g s)) (v l) (v (g t))]
  have hc : Countable ℝ := hdj.countable_of_isOpen_disjoint
    (fun _ => Metric.isOpen_ball.preimage hv)
    (fun t => ⟨g t,Metric.mem_ball_self (half_pos hd)⟩)
  exact not_countable hc

theorem plane_read (A : LorentzAction S L) {n : Spatial} (hn : ‖n‖ = 1)
    (x : H) (h : ∀ᵐ p ∂S.μ x, ⟪p.2,n⟫_ℝ = 0)
    (g : ℝ → L) (hg : ∀ s, A.momentum (g s) = rapidityMap n (Real.exp s)) (s t : ℝ) :
    S.read (spectralEvent (boostEvent n t)) ((A.motion (g s)).W x) =
      if s = t then (A.motion (g s)).W (x - S.cut 0 x) else 0 := by
  have hb := spectralEvent_bounded (boostEvent_measurable n t)
  have hc : BoundedSymbol (spectralEvent (boostEvent n t) ∘ A.momentum (g s)) := by
    refine ⟨hb.1.comp (A.motion _).continuous.measurable,1,fun p => ?_⟩
    by_cases e : A.momentum (g s) p ∈ boostEvent n t <;> simp [spectralEvent,e]
  rw [(A.motion (g s)).implement _ hb]
  have hp : ∀ᵐ p ∂S.μ x,
      (spectralEvent (boostEvent n t) ∘ A.momentum (g s)) p =
        if s = t then 1 - energySymbol 0 p else 0 := by
    filter_upwards [h,support_ae S x] with p h₀ h₁
    rw [Function.comp_apply,hg]
    exact boostEvent_read hn p ((norm_nonneg _).trans (S.support_future p h₁)) h₀ s t
  by_cases e : s = t
  · have ho : BoundedSymbol (fun _ => 1) := ⟨measurable_const,1,fun _ => norm_one.le⟩
    simp only [if_pos e] at hp ⊢
    rw [read_same S hc (ho.diff (energySymbol_bounded 0)) x hp,
      S.sub ho (energySymbol_bounded 0),S.one,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply]
    rfl
  · simp only [if_neg e] at hp ⊢
    rw [(read_kills_iff S hc x).mpr hp,map_zero]

theorem plane_ground [TopologicalSpace.SeparableSpace L] (A : LorentzAction S L)
    {n : Spatial} (hn : ‖n‖ = 1) (x : H) (h : ∀ᵐ p ∂S.μ x, ⟪p.2,n⟫_ℝ = 0) :
    S.cut 0 x = x := by
  choose g hg using fun s => A.boost n hn (Real.exp s) (Real.exp_pos s)
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply orbit_bound (fun l => (A.motion l).W x) (A.continuous x) g
  intro s t hst
  have hb := S.cost (spectralEvent_bounded (boostEvent_measurable n s)) 1 (fun p => by
    by_cases e : p ∈ boostEvent n s <;> simp [spectralEvent,e])
  have he := ContinuousLinearMap.le_of_opNorm_le _ hb
    ((A.motion (g s)).W x - (A.motion (g t)).W x)
  rw [map_sub,plane_read A hn x h g hg,plane_read A hn x h g hg,
    if_pos rfl,if_neg (Ne.symm hst),sub_zero,LinearIsometryEquiv.norm_map,one_mul] at he
  rw [dist_eq_norm]
  exact he

#print axioms XuGap.SelectedSector.orbit_bound
#print axioms XuGap.SelectedSector.plane_read
#print axioms XuGap.SelectedSector.plane_ground
end XuGap.SelectedSector
