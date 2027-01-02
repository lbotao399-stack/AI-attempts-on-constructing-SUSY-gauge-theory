import ExactContacts.WidthCost

/-!
# One interval for the variance, the full link density, and all bounded continuous probes
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

def Stable (β h ε : ℝ) : Prop :=
  h^2 * (∫ U, l.deviation β U ^2 * l.W β U ∂linkMeasure n) ≤
    ε^2 * l.Z β ∧
  ∀ z : ℂ, ‖z‖ ≤ h/2 →
    (∫ U, ‖l.multiplier β z U - 1‖^2 * l.W β U ∂linkMeasure n) ≤ ε^2 * l.Z β ∧
    ‖l.reading β z 1 - (l.Z β : ℂ)‖ ≤ ε*l.Z β ∧ l.Z β / 2 ≤ ‖l.reading β z 1‖ ∧
    l.reading β z 1 ≠ 0 ∧
    ∀ F : Config n → ℂ, Continuous F → (∀ U, ‖F U‖ ≤ 1) →
      ‖l.reading β z F / l.reading β z 1 - l.reading β 0 F / (l.Z β : ℂ)‖ ≤ 4*ε

theorem stable {ε : ℝ} (s : 0 ≤ β-h) (p : 0 ≤ h) (v : 0 < ε) (e : ε ≤ 1/2)
    (a : 32*l.change β h ≤ ε^2) : l.Stable β h ε := by
  have q : l.change β h ≤ 1/2 := by nlinarith only [a,e,v]
  have y : 0 ≤ l.Z β := integral_nonneg (l.nn _)
  refine ⟨(l.variance_change s p q).trans (mul_le_mul_of_nonneg_right ?_ y),?_⟩
  · linarith only [l.change_nn s p,a]
  intro z u
  obtain ⟨w,r,t⟩ := l.majority s p v e a u
  exact ⟨(l.complex_change s p q u).trans (mul_le_mul_of_nonneg_right a y),
    w,r,t,fun _ g b => l.ratio_error s p v e a u g b⟩

variable {a b : ℝ} {m : ℕ → ℕ} [∀ j, NeZero (m j)] {f : ℕ → ℝ → ℝ}
    {u : ℕ → ℝ} (L : ∀ j, TiltLaw (m j) P)

theorem stable_ae (q : a ≤ b) (k : 0 < c) (s : ∀ N, rises a b c (f N))
    (w : ∀ᶠ N in atTop, 2 ≤ f N a ∧ 0 ≤ u N ∧ u N ≤ 1/2)
    (j : Summable fun N => (u N)^2)
    (e : ∀ᶠ N in atTop, ∀ y, 1 ≤ y → y ≤ f N a →
      y * (L N).average y ≤ C*(m N:ℝ)^4) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ᶠ N in atTop,
        (L N).Stable (f N x) (radius (m N) (f N a) (u N)) ε := by
  let r := fun N => radius (m N) (f N a) (u N)
  have p : ∀ᶠ N in atTop, 0 ≤ r N ∧ 1 ≤ f N a - r N := by
    filter_upwards [w] with N y
    exact ⟨radius_nonneg _ _ y.2.1, by unfold r;linarith only [radius_small (m N) y.1 y.2.2,y.1]⟩
  have d := change_ae (r:=r) L q k s (p.mono fun _ y => ⟨y.1,by linarith only [y.2]⟩)
    (j.mul_left (2*C)) (by
      filter_upwards [p,e,w] with N v h i
      exact (L N).price i.1 i.2.2 (h _ v.2 (sub_le_self _ v.1)))
  filter_upwards [d,ae_restrict_mem measurableSet_Icc] with x g b
  intro ε t i
  filter_upwards [p,(g.const_mul 32).eventually_le_const
    (show 32*0 < ε^2 by rw [mul_zero];positivity)] with N v y
  exact (L N).stable (change_on k (s N) (by linarith only [v.2]) b) v.1 t i y

end TiltLaw

end ExactContacts.Curvature
