import XuGap.PullBoost

/-!
# Finite Lorentz tensor weights in an arbitrary frame

The representation hypothesis concerns the reference diagonal
subgroup. It applies to every lift with the indicated matrix.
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)

def PointLorentz.Weights (R : PointLorentz C B) :=
  ∀ s, ∃ (I : Finset ℝ) (a : ℝ → V), s = ∑ i ∈ I, a i ∧
    ∀ i ∈ I, ∀ t g, B.matrix g = longSpin (Real.exp (t/2)) →
      R.act g⁻¹ (a i) = (Real.exp (t*i) : ℂ) • a i

variable (R)

def RestAxes.localAct (t : ℝ) : Module.End ℂ V :=
  (R.act r.rot⁻¹).comp ((R.pull t).comp (R.act r.rot))

theorem RestAxes.apply_local (t : ℝ) (v : V) :
    R.act r.rot (r.localAct R t v) = R.pull t (R.act r.rot v) :=
  R.undo _ _

theorem RestAxes.local_charge (t : ℝ) (s : V) :
    F.rightHook.q (oppositeColumn u) (r.localAct R t s) =
      (Real.exp (t/2):ℂ) • r.localAct R t (F.rightHook.q (oppositeColumn u) s) := by
  apply R.injective r.rot
  rw [r.charge,r.apply_local,map_smul,r.apply_local,r.charge,R.pull_charge]

theorem RestAxes.local_direction (t : ℝ) (s : V) :
    r.localAct R t (F.nullD u s) =
      (Real.exp t:ℂ) • F.nullD u (r.localAct R t s) := by
  apply R.injective r.rot
  rw [r.apply_local,map_smul,r.derivative,r.derivative,r.apply_local,R.pull_momentum]

variable {R}

theorem RestAxes.weights (h : R.Weights) (s : V) :
    ∃ (I : Finset ℝ) (a : ℝ → V), s = ∑ i ∈ I, a i ∧
      ∀ i ∈ I, ∀ t, r.localAct R t (a i) = (Real.exp (t*i):ℂ) • a i := by
  obtain ⟨I,a,e,k⟩ := h (R.act r.rot s)
  refine ⟨I,fun i => R.act r.rot⁻¹ (a i),?_,?_⟩
  · rw [← map_sum,← e,R.cancel]
  intro i hi t
  apply R.injective r.rot
  rw [r.apply_local,map_smul,R.undo]
  exact k i hi t _ (B.forward_symbol t)

#print axioms XuGap.RestAxes.apply_local
#print axioms XuGap.RestAxes.local_charge
#print axioms XuGap.RestAxes.local_direction
#print axioms XuGap.RestAxes.weights

end XuGap
