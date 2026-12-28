import XuGap.ChartTrajectory

/-!
# Positive boost weight forces the vacuum mean to vanish

The reference field must be fixed as energy varies. Compare the
reference energy with one half, using the invariant vacuum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

theorem PointTurn.mean {g : Λ} {c : ℂ} (a : PointTurn C g c s f) :
    C.mean f = c * C.mean s := by
  have h : Z.action.transform g Z.fields.vacuum = Z.fields.vacuum :=
    Subtype.ext (Z.fixed g)
  have k := a Z.fields.vacuum Z.fields.vacuum
  rw [h] at k
  exact k

theorem SpinFrame.component.zero_mean (a : T.component C j s f) (hj : 0 < j) :
    C.mean s = 0 := by
  let E : GapScale := ⟨1/2,by norm_num,by norm_num⟩
  have h : boostFactor (E:ℝ) j ≠ 1 := by
    have h₁ : 1 < 1/(E:ℝ) := by norm_num [E]
    have h₂ : 1 < Real.exp (Real.log (1/(E:ℝ))*j) :=
      Real.one_lt_exp_iff.mpr (mul_pos (Real.log_pos h₁) hj)
    unfold boostFactor
    exact_mod_cast h₂.ne'
  have hu : boostFactor (physicalUnit:ℝ) j = 1 := by simp [boostFactor,physicalUnit]
  exact (mul_eq_zero.mp (show (boostFactor (E:ℝ) j - 1) * C.mean s = 0 by
    rw [sub_mul,← (a E).mean,(a physicalUnit).mean,hu,sub_self])).resolve_left (sub_ne_zero.mpr h)

theorem SpinFrame.component.odd_frames (a : T.component C j s f)
    (A : CapLift Z.action) (hf : C.HasParity true f) :
    ∃ K : ℝ, ∀ e : GapScale, Nonempty (OddBoost e j K (C.trajectory e s)) := by
  obtain ⟨k⟩ := hf.fixed zero_lt_one
  obtain ⟨K,⟨b⟩⟩ := a.fixed.odd_family (C.full_coherent s) (C.full_coherent f) A k.outer
  refine ⟨K,fun e => ?_⟩
  rw [C.trajectory_slice]
  exact ⟨b.frame e e.prop.1 e.prop.2⟩

theorem SpinFrame.component.even_frames (a : T.component C j s f)
    (A : CapLift Z.action) (hf : C.HasParity false f) :
    ∃ K : ℝ, ∀ e : GapScale, Nonempty (EvenDirection e j K (spinRay u) (C.trajectory e s)) := by
  obtain ⟨K,⟨b⟩⟩ := a.fixed.even_family (C.full_coherent s) (C.full_coherent f) A
    (hf.inner zero_lt_one v).limit
  refine ⟨K,fun e => ?_⟩
  rw [C.trajectory_slice]
  exact ⟨b.frame e e.prop.1 e.prop.2⟩

#print axioms XuGap.PointTurn.mean
#print axioms XuGap.SpinFrame.component.zero_mean
#print axioms XuGap.SpinFrame.component.odd_frames
#print axioms XuGap.SpinFrame.component.even_frames

end XuGap
