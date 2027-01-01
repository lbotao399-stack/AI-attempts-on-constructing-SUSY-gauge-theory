import ChargeLimit.TurnFamily

/-! A bounded holomorphic function on a disk with a variable length scale. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.DiskJet

variable {f : ℂ → ℂ} {L r M a b : ℝ} {z : ℂ}

structure Region (f : ℂ → ℂ) (L r M : ℝ) : Prop where
  length : 0 ≤ L
  radius : 0 < r
  atPoint : ∀ z, L * ‖z‖ < r → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ M

lemma Region.center (h : Region f L r M) : DifferentiableAt ℂ f 0 ∧ ‖f 0‖ ≤ M :=
  h.atPoint _ (by simpa using h.radius)

def step (f : ℂ → ℂ) := dslope f (0:ℂ)

lemma equation (f : ℂ → ℂ) (z : ℂ) : z * step f z = f z - f 0 := by
  simpa only [step,sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z

lemma Region.flat (h : Region f 0 r M) : step f = 0 := by
  have hg (z : ℂ) := h.atPoint z (by simpa using h.radius)
  have hd : Differentiable ℂ f := fun z => (hg z).1
  have hb : Bornology.IsBounded (range f) := by
    apply (show Bornology.IsBounded (closedBall (0:ℂ) M) from isBounded_closedBall).subset
    rintro _ ⟨z,rfl⟩
    simpa using (hg z).2
  have he : f = fun _ => f 0 := funext fun z => hd.apply_eq_apply_of_bounded hb z 0
  funext z
  by_cases hz : z = 0
  · subst z
    rw [step,dslope_same,he]
    simp
  rw [step,dslope_of_ne _ hz,slope_def_field,he]
  simp

lemma Region.interior (h : Region f L r M) :
    IsOpen {z : ℂ | L * ‖z‖ < r} ∧ (0:ℂ) ∈ {z : ℂ | L * ‖z‖ < r} :=
  ⟨isOpen_lt (continuous_const.mul continuous_norm) continuous_const,by simpa using h.radius⟩

end ChargeLimit.DiskJet
