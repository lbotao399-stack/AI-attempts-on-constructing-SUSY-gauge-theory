import XuGap.ProbeMean
import XuGap.VelocityCurl

/-!
# The four physical directions before continuation of the time coordinate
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
variable {I : Type} {P₀ : Separated I V} {P : PointParity R}
  {ρ : SphereLaw} {φ : AngleTest} {L : I → ℝ → SpherePair V}

def euclidAxis (j : Fin 4) : Momentum := EuclideanSpace.single j 1

def PointMultiplet.vectorEnd (F : PointMultiplet Z.fields.susy V τ) (w : Momentum) :
    Module.End ℂ V :=
  ∑ j, (w j : ℂ) • pauliRead j (fun k => F.deriv k.1 k.2)

omit [MeasurableSpace Λ] in
theorem PointMultiplet.vectorEnd_apply (F : PointMultiplet Z.fields.susy V τ)
    (w : Momentum) (v : V) :
    F.vectorEnd w v = F.vector w v := by
  let e : Module.End ℂ V →ₗ[ℂ] V := LinearMap.applyₗ (R := ℂ) v
  change e (F.vectorEnd w) = _
  simp only [vectorEnd,vector,map_sum,map_smul,pauliRead_map]
  rfl

theorem PointParity.odd_label (P : PointParity R) (h : SingleParity F true s) :
    P.sign s = -s := by
  apply F.detects
  intro i p
  have k : F.smear i false s = 0 := h i
  cases p <;> simp [P.test,k]

theorem PointParity.oneForm (P : PointParity R) (w : Momentum) (d : WeylPair) :
    P.sign (F.oneForm w d) = -F.oneForm w d := P.odd_label (F.oneForm_odd _ _)

#print axioms XuGap.PointMultiplet.vectorEnd_apply
#print axioms XuGap.PointParity.odd_label
#print axioms XuGap.PointParity.oneForm

end XuGap
