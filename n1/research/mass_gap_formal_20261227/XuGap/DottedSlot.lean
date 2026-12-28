import XuGap.ScalarSource
import XuGap.DottedDeterminant

/-!
# First descent at an arbitrary oriented pair of dotted columns

Derive the identity on every real test from the anomaly equation.
The formula with a complementary column includes the undotted
variation of the scalar and will be used for the mixed primitive.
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

variable {l b : V} {z : WeylPair}
variable {d t y' : WeylPair} (a : ScalarSource C s l)

def PointMultiplet.c₁ (F : PointMultiplet Z.fields.susy V τ) := -1 / (2 * F.cX)

def PointMultiplet.slotA (F : PointMultiplet Z.fields.susy V τ) (d : WeylPair) (i : Fin 2)
    (y : WeylPair) := F.c₁ • F.rightHook.q d (F.rightHook.j i y)

include a in
theorem ScalarSource.bar_pair (i k : Fin 2) :
    F.c₁ • F.bar 1 (F.bar 0 (F.J i k)) = F.deriv i k s := by
  apply F.detects
  intro t p
  have g : F.smear t true s = 0 := a.scalar.1 t
  have h : F.c₁ = (F.fz t).c₁ := by rw [FZ.c₁,F.common]; rfl
  cases p
  · have b := (F.fz t).first_descent i k
    rw [FZ.a,map_smul] at b
    simpa only [map_smul,F.hbar,F.hd,F.hJ,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,a.smears,h] using b
  simp [F.hbar,F.hd,F.hJ,g]

include a in
theorem ScalarSource.left_component (i : Fin 2) :
    F.c₁ • (F.bar 0 (F.J i 1) - F.bar 1 (F.J i 0)) = (1/2:ℂ) • F.Q i s := by
  apply F.detects
  intro t p
  have g : F.smear t true s = 0 := a.scalar.1 t
  cases p
  · simp [F.hbar,F.hQ,F.hJ,g]
  have b := (F.fz t).minus_component i
  rw [FZ.a] at b
  have h : F.c₁ = (F.fz t).c₁ := by rw [FZ.c₁,F.common]; rfl
  simp only [map_smul,map_sub,F.hbar,F.hQ,F.hJ,Bool.not_true,Bool.false_eq_true,
    if_false,a.smears,h,smul_sub,b]
  abel

include a in
theorem ScalarSource.first_slot (h : dottedDet d z = 1) (i : Fin 2) (y : WeylPair) :
    F.rightHook.q z (F.slotA d i y) = F.rightHook.p i y s := by
  rw [PointMultiplet.slotA,map_smul,HookFrame.dotted_pair,h,one_smul]
  simp only [HookFrame.j,HookFrame.p,PointMultiplet.rightHook,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,smul_add]
  rw [smul_comm F.c₁ (y 0),smul_comm F.c₁ (y 1),a.bar_pair,a.bar_pair]

#print axioms XuGap.ScalarSource.bar_pair
#print axioms XuGap.ScalarSource.left_component
#print axioms XuGap.ScalarSource.first_slot

end XuGap
