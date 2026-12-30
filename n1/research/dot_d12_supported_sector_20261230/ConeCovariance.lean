import ConeFourier
import GraphCommutation
open Set MeasureTheory
open scoped InnerProductSpace Topology
namespace DotD12Covariance
variable {E P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The physical closed forward and backward cones, written with
the original time and spatial momentum coordinates. -/
def forwardCone (time : E →L[ℝ] ℝ) (space : E →L[ℝ] P) : Set E :=
  {p | ‖space p‖ ≤ time p}
def backwardCone (time : E →L[ℝ] ℝ) (space : E →L[ℝ] P) : Set E :=
  {p | ‖space p‖ ≤ -time p}

theorem forward_closed (time : E →L[ℝ] ℝ) (space : E →L[ℝ] P) :
    IsClosed (forwardCone time space) :=
  isClosed_le space.continuous.norm time.continuous

theorem backward_closed (time : E →L[ℝ] ℝ) (space : E →L[ℝ] P) :
    IsClosed (backwardCone time space) :=
  isClosed_le space.continuous.norm time.continuous.neg

/-- The forward and backward physical cones intersect at the tip;
joint injectivity is the ordinary coordinate read. -/
theorem cone_intersection (time : E →L[ℝ] ℝ) (space : E →L[ℝ] P)
    (hi : Function.Injective (fun p => (time p,space p))) :
    forwardCone time space ∩ backwardCone time space = {0} := by
  apply Set.Subset.antisymm
  · intro p hp
    have h1 : ‖space p‖ ≤ time p := hp.1
    have h2 : ‖space p‖ ≤ -time p := hp.2
    have hn := norm_nonneg (space p)
    have ht : time p = 0 := by linarith
    have hs : ‖space p‖ = 0 := by linarith
    apply Set.mem_singleton_iff.mpr
    apply hi
    simp [ht,norm_eq_zero.mp hs]
  · rintro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    simp [forwardCone,backwardCone]

end DotD12Covariance
#print axioms DotD12Covariance.forward_closed
#print axioms DotD12Covariance.backward_closed
#print axioms DotD12Covariance.cone_intersection

namespace DotD12Covariance
variable {H W X : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Literal weak-commutant covariance identity in Sectors Theorem
2(c): the forward translation coefficient is the backward coefficient
with the adjoint word and TΩ. The fields themselves need not be bounded. -/
theorem forward_backward_read (eval : W → H) (mul : W → W → W)
    (dual : W → W) (one : W) (shift : X → W → W)
    (U : X → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hmul : ∀ a, eval (mul a one) = eval a)
    (hshift : ∀ x a, eval (shift x a) = U x (eval a))
    (hdual : ∀ x a, eval (dual (shift x a)) = U x (eval (dual a)))
    (hT : DotD12Weak.WeakCommutes eval mul dual T) :
    ∀ x a, ⟪T.adjoint (eval one), U x (eval a)⟫_ℂ =
      ⟪eval (dual a), (U x).adjoint (T (eval one))⟫_ℂ := by
  intro x a
  rw [T.adjoint_inner_left,← hshift]
  have h := hT (shift x a) one one
  rw [hmul,hmul,hdual] at h
  rw [(U x).adjoint_inner_right]
  exact h

/-- Once the paired coefficient is constant, both vacuum vectors
are invariant under the adjoint translations. The right coefficient
uses the dense dual roster via actual dual involution. -/
theorem both_vacuum_invariant
    (eval : W → H) (dual : W → W) (one : W) (U : X → H →L[ℂ] H)
    (T : H →L[ℂ] H) (hd : DenseRange eval) (hdual : Function.Involutive dual)
    (hread : ∀ x a, ⟪T.adjoint (eval one), U x (eval a)⟫_ℂ =
      ⟪eval (dual a), (U x).adjoint (T (eval one))⟫_ℂ)
    (x0 : X) (hU0 : U x0 = 1)
    (hconst : ∀ x a, ⟪T.adjoint (eval one), U x (eval a)⟫_ℂ =
      ⟪T.adjoint (eval one),eval a⟫_ℂ) :
    (∀ x, (U x).adjoint (T.adjoint (eval one)) = T.adjoint (eval one)) ∧
    (∀ x, (U x).adjoint (T (eval one)) = T (eval one)) := by
  have hzero : ∀ x a, ⟪T.adjoint (eval one), U x (eval a)⟫_ℂ =
      ⟪eval (dual a), T (eval one)⟫_ℂ := by
    intro x a
    have hh := hread x0 a
    rw [hU0, ContinuousLinearMap.adjoint_one] at hh
    exact (hconst x a).trans hh
  refine ⟨DotD12Weak.invariant_from_constant_coefficient eval hd U _ hconst,?_⟩
  intro x
  apply ext_inner_left ℂ
  intro v
  have hr : ∀ v ∈ Set.range eval,
      ⟪v,(U x).adjoint (T (eval one))⟫_ℂ = ⟪v,T (eval one)⟫_ℂ := by
    rintro _ ⟨a,rfl⟩
    have hh := (hread x (dual a)).symm.trans (hzero x (dual a))
    rwa [hdual a] at hh
  exact hd.induction hr (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)) v

/-- The actual weak read and the two vacuum invariance conclusions
give original translation commutation. The only field input here is
the covariant action of the polynomial word on the invariant vacuum. -/
theorem translation_commutes_on_original_words [AddCommGroup W] [Module ℂ W]
    (eval : W →ₗ[ℂ] H) (hd : DenseRange eval)
    (A : W → H) (shift : X → W → W) (U : X → H →L[ℂ] H)
    (T : H →L[ℂ] H)
    (hread : ∀ a, T (eval a) = A a)
    (hshift : ∀ x a, U x (eval a) = eval (shift x a))
    (hcov : ∀ x a, U x (A a) = A (shift x a)) :
    ∀ x, Commute T (U x) := by
  intro x
  apply DotD12Extension.ext_cyclic eval hd
  intro a
  change T (U x (eval a)) = U x (T (eval a))
  rw [hshift,hread,hread,hcov]

end DotD12Covariance
#print axioms DotD12Covariance.forward_backward_read
#print axioms DotD12Covariance.both_vacuum_invariant
#print axioms DotD12Covariance.translation_commutes_on_original_words
