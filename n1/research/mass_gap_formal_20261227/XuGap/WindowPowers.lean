import XuGap.ExteriorTurns

/-!
# Remainder estimates on the finite input list at one separation

The power and threshold may depend on the fixed angle, fixed test and
ordered input pair. The rotated input labels stay in the chosen window.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable (D : TensorLaw P B₀)
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {Y : SpecialTensor R} {s : V}

def TensorWindow.poleInput (A : TensorWindow B₀ m) (R : PointLorentz C B)
    (a : PoleAngles) (v : V) : SlotSpace m :=
  A.compress (R.poleSpin B₀ a).symm.toLinearMap (A.read v)

variable {v w : V} (a : PoleAngles)

theorem TensorWindow.pole_read (A : TensorWindow B₀ m) (R : PointLorentz C B)
    (h : A.covers v) : A.poleInput R a v = A.read ((R.poleSpin B₀ a).symm v) := by
  unfold TensorWindow.covers at h
  rw [poleInput,compress,LinearMap.comp_apply,LinearMap.comp_apply,h]
  rfl

include D in
theorem TensorLaw.pole_restore (h : A.covers v) :
    A.restore (A.poleInput R a v) = (R.poleSpin B₀ a).symm v := by
  rw [A.pole_read a R h,A.restore_read]
  change B₀.central A.mask ((B.rest a.1.property).fieldTurn R B₀ 1 (-(a.2.val:ℂ)) v) = _
  rw [D.central_field,← A.restore_read,show A.restore (A.read v) = v from h]
  rfl

def TensorWindow.poleEstimate (A : TensorWindow B₀ m) (R : PointLorentz C B)
    (P₀ : Separated I V) (A₀ : SiteData I V) (T : PolynomialRows V d m)
    (b : Bool) (v w : V) : Prop :=
  ∀ (a : PoleAngles) (k : I), ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in atTop,
    ‖SiteData.rate b t *
     (A₀.obs k (relativeSite t timePole.val)
       (A.restore (A.poleInput R a v)) (A.restore (A.poleInput R a w)) -
       P₀.eval k (T.series t timePole (A.poleInput R a v) (A.poleInput R a w)))‖ ≤
      C * Real.exp (-δ*t)

variable (L : ExteriorTurns R B₀ P₀ A₀)

theorem ExteriorTurns.powers (ha : A.contains Y s)
    (h : CollisionList Y s (A.poleEstimate R P₀ A₀ T)) :
    CollisionList Y s ((L.orbit D A).powers T) := by
  refine CollisionList.combine ha h ?_
  intro b v w hv e a k
  have H := e a k
  simp only [D.pole_restore a hv.1,D.pole_restore a hv.2] at H
  simp only [A.pole_read a R hv.1,A.pole_read a R hv.2] at H
  exact H

#print axioms XuGap.TensorWindow.pole_read
#print axioms XuGap.TensorLaw.pole_restore
#print axioms XuGap.ExteriorTurns.powers

end XuGap
