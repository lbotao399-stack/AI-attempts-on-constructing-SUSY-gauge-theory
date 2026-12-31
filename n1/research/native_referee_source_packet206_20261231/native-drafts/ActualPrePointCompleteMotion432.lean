import ActualPrePointSpatial432
import Mathlib.Analysis.Normed.Operator.Extend

/-! Extend the actual algebraic selected-carrier motion to the
same Hilbert completion. A dense isometric inclusion is the
range of the original finite word read, not a different carrier.
Uniform contraction and strong limits on finite words suffice. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Filter
open scoped Topology BigOperators
noncomputable section
variable {H0 H : Type} [NormedAddCommGroup H0] [InnerProductSpace ℂ H0]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {α : Type}

/-- Completion extension retains the actual algebraic action and
the uniform operator norm, and upgrades the strong limit at the
identity to every vector. -/
theorem actualCompleteStrongMotion
    (inc : H0→ₗ[ℂ] H) (dense : DenseRange inc)
    (iso : ∀ x,‖inc x‖=‖x‖)
    (T : α→H0→ₗ[ℂ] H0) (l : Filter α)
    (contract : ∀ t x,‖T t x‖≤‖x‖)
    (core : ∀ x,Tendsto (fun t=>T t x) l (𝓝 x)) :
    ∃ E : α→H→L[ℂ] H,
      (∀ t x,E t (inc x)=inc (T t x)) ∧
      (∀ t x,‖E t x‖≤‖x‖) ∧
      (∀ x,Tendsto (fun t=>E t x) l (𝓝 x)) := by
  let E (t : α) : H→L[ℂ] H := (inc.comp (T t)).extendOfNorm inc
  have hbound (t : α) (x : H0) : ‖inc.comp (T t) x‖≤1*‖inc x‖ := by
    rw [LinearMap.comp_apply,iso,one_mul,iso]
    exact contract t x
  have he (t : α) (x : H0) : E t (inc x)=inc (T t x) :=
    LinearMap.extendOfNorm_eq dense ⟨1,hbound t⟩ x
  have hc (t : α) (x : H) : ‖E t x‖≤‖x‖ := by
    simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le dense 1 (hbound t) x
  refine ⟨E,he,hc,?_⟩
  intro ψ
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨x,hx⟩ := Metric.denseRange_iff.mp dense ψ (ε/3) (by positivity)
  have hsmall := Metric.tendsto_nhds.mp (core x) (ε/3) (by positivity)
  filter_upwards [hsmall] with t ht
  have h1 : dist (E t ψ) (E t (inc x))≤dist ψ (inc x) := by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    exact hc t _
  have h2 : dist (E t (inc x)) (inc x)=dist (T t x) x := by
    rw [he,dist_eq_norm,dist_eq_norm,←map_sub,iso]
  have h3 : dist (inc x) ψ < ε/3 := by simpa only [dist_comm] using hx
  have htri := (dist_triangle (E t ψ) (E t (inc x)) ψ).trans
    (add_le_add_left (dist_triangle (E t (inc x)) (inc x) ψ) _)
  rw [h2] at htri
  linarith

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCompleteStrongMotion

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Filter
open scoped Topology InnerProductSpace
noncomputable section
variable {H0 H : Type} [NormedAddCommGroup H0] [InnerProductSpace ℂ H0]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {M : Type} [AddMonoid M]

/-- Dense extension preserves the exact additive law of the
actual shift family, not only pointwise convergence. -/
theorem actualCompleteMotionLaw
    (inc : H0→ₗ[ℂ] H) (dense : DenseRange inc)
    (T : M→H0→ₗ[ℂ] H0) (E : M→H→L[ℂ] H)
    (h0 : T 0=1) (hadd : ∀ a b,T (a+b)=T a*T b)
    (he : ∀ t x,E t (inc x)=inc (T t x)) :
    E 0=1 ∧ ∀ a b,E (a+b)=E a*E b := by
  constructor
  · ext x
    have h : (E 0 : H→H)=id :=
      dense.equalizer (E 0).continuous continuous_id (by
        funext y
        rw [Function.comp_apply,Function.comp_apply,he,h0]
        rfl)
    exact congrFun h x
  · intro a b
    ext x
    have h : (E (a+b) : H→H)=(E a : H→H) ∘ E b :=
      dense.equalizer (E (a+b)).continuous ((E a).continuous.comp (E b).continuous) (by
        funext y
        simp only [Function.comp_apply,he,hadd,LinearMap.mul_apply])
    exact congrFun h x

/-- The exact commute relation between the descended physical
time and spatial shifts extends on the same completion. -/
theorem actualCompleteMixedMotion
    {N : Type}
    (inc : H0→ₗ[ℂ] H) (dense : DenseRange inc)
    (T : M→H0→ₗ[ℂ] H0) (U : N→H0→ₗ[ℂ] H0)
    (E : M→H→L[ℂ] H) (F : N→H→L[ℂ] H)
    (he : ∀ t x,E t (inc x)=inc (T t x))
    (hf : ∀ a x,F a (inc x)=inc (U a x))
    (comm : ∀ t a,T t*U a=U a*T t) :
    ∀ t a,E t*F a=F a*E t := by
  intro t a
  ext x
  have h : ((E t : H→H) ∘ F a)=((F a : H→H) ∘ E t) :=
    dense.equalizer ((E t).continuous.comp (F a).continuous)
      ((F a).continuous.comp (E t).continuous) (by
        funext y
        simp only [Function.comp_apply,he,hf]
        exact congrArg inc (congrArg (fun f : H0→ₗ[ℂ] H0=>f y) (comm t a)))
  exact congrFun h x

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCompleteMotionLaw
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCompleteMixedMotion
