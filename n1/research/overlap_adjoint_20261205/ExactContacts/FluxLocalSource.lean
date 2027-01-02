import ExactContacts.FluxDominate
import ExactContacts.FluxUniform

/-! # Rough mass of every complex separated pair in total variation -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

attribute [local instance] Radial.linkProb

variable {Q : Programme} (X : Auxiliary Q) {f g : GoT.Test}

theorem dominated (s : SepP X.d [f,g]) :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ i N, ∀ R, R ≤ d → ∀ A,
      ‖Marked.density X i N f g A‖ ≤
        B * Marked.spreadDensity (Q.tr.β i N) R A := by
  have h := separated_of_tests s
  obtain ⟨r,p,q⟩ := positive_radius X.d_pos (h.first.prod h.second) h.inside
  let C := 256 * (SchwartzMap.seminorm ℂ 0 0 f * SchwartzMap.seminorm ℂ 0 0 g)
  have v : 0 ≤ C := by unfold C; positivity
  refine ⟨r/4,C*2+1,by positivity,by positivity,?_⟩
  intro i N R u A
  have e := (tail_upper (X.lattice N) (Q.tr.β i N) p A).trans
    (mul_le_mul_of_nonneg_left (spread_anti (X.lattice N) _ A u) (by norm_num))
  refine (separated_abs X i N s q A).trans ((mul_le_mul_of_nonneg_left e v).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (spread_nonneg (X.lattice N) _ _ _)

def variation (i N : ℕ) (f g : GoT.Test) (S : Set (Config (X.size N))) : ℝ :=
  (X.Z i N * Q.tr.a N)^2 *
    (∫ A in S, ‖Marked.density X i N f g A‖ ∂linkMeasure (X.size N)) /
      (Magnetic.vacuum (X.size N) (Q.tr.β i N) 0).re

theorem variation_nonneg (i N : ℕ) (f g : GoT.Test) (S : Set (Config (X.size N))) :
    0 ≤ variation X i N f g S :=
  div_nonneg (mul_nonneg (scale_pos X i N).le (integral_nonneg fun _ => norm_nonneg _))
    (MagneticVacuum.original_pos X i N).le

theorem window_variation (s : SepP X.d [f,g]) (h : SpreadBound X) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ∀ (w : Finset (Site (X.size N))) (t : ℝ), 0 < t →
        variation X i N f g (rough true w t) ≤ K * (w.card / (Q.tr.β i N * t^2)) := by
  obtain ⟨d,B,a,b,j⟩ := dominated X s
  obtain ⟨C,p,y⟩ := projection_bound
  obtain ⟨r,v,k⟩ := y X
  let R := min r d
  obtain ⟨D,l⟩ := h R (lt_min v a)
  refine ⟨B*C*(|D|+1),by positivity,?_⟩
  filter_upwards [l,Q.tr.side_lim.eventually_ge_atTop (2*X.d)] with i z u
  filter_upwards [z,k,(running Q.tr i).eventually_gt_atTop 0,running_ceiling X i] with N m q e o
  intro w t ht
  have g₀ := MagneticVacuum.original_pos X i N
  have m' := m.trans (mul_le_mul_of_nonneg_right ((le_abs_self D).trans
    (le_add_of_nonneg_right zero_le_one)) g₀.le)
  have L := q i u e o R (min_le_left _ _) w t ht
  have H := (Marked.density_continuous X i N f g).integrable_of_hasCompactSupport
    (μ:=linkMeasure (X.size N)) (HasCompactSupport.of_compactSpace _)
  have M := integral_mono (H.norm.integrableOn (s:=rough true w t))
    ((spread_integrable (X.lattice N) (Q.tr.β i N) R).const_mul B).integrableOn
    (j i N R (min_le_right _ _))
  rw [integral_const_mul] at M
  rw [variation,div_le_iff₀ g₀]
  have u₀ := mul_le_mul_of_nonneg_left (M.trans (mul_le_mul_of_nonneg_left L b.le))
    (scale_pos X i N).le
  let F := (w.card:ℝ) / (Q.tr.β i N * t^2)
  have i₀ : 0 ≤ F := by unfold F; positivity
  have h₀ := mul_le_mul_of_nonneg_left m' (show 0 ≤ B*C*F by positivity)
  unfold F at h₀
  linarith only [u₀,h₀]

end ExactContacts.FluxShift
