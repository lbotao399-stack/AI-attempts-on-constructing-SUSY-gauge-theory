import XuGap.PauliOrientation
import XuGap.DensityLine

/-!
# Lower stress and axial components of the same physical multiplet
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}
variable (U : SpinStress V) {κ : ℝ} {l : ℂ}

def PointMultiplet.lowerJ (F : PointMultiplet Z.fields.susy V τ) (i : HookIdx) :=
  pauliRead i (fun x => F.J x.1 x.2)

def PointMultiplet.orderedCurrent (F : PointMultiplet Z.fields.susy V τ)
    (x y : SpinSlot) := F.deriv x.1 x.2 (F.J y.1 y.2)

def PointMultiplet.lowerStar (F : PointMultiplet Z.fields.susy V τ) :=
  readTwo (starTwo (exteriorTwo F.orderedCurrent))

theorem PointMultiplet.stress_lower (F : PointMultiplet Z.fields.susy V τ)
    (i j k : HookIdx) :
    cartesian (F.rightHook.stress U) i j k = F.axisEnd i (readTwo U j k) := by
  rw [F.axis_eval]
  have h (x y : SpinSlot) :
      pauliRead k (F.rightHook.stress U x y) = F.deriv x.1 x.2 (pauliRead k (U y)) :=
    (pauliRead_map _ _ _).symm
  simp only [cartesian,readTwo,h,pauliRead_map]

theorem PointMultiplet.ordered_lower (F : PointMultiplet Z.fields.susy V τ)
    (i j : HookIdx) :
    readTwo F.orderedCurrent i j = F.axisEnd i (F.lowerJ j) := by
  rw [F.axis_eval]
  have e (x : SpinSlot) : pauliRead j (F.orderedCurrent x) = F.deriv x.1 x.2 (F.lowerJ j) :=
    (pauliRead_map _ _ _).symm
  simp only [readTwo,e]

theorem PointMultiplet.star_lower (F : PointMultiplet Z.fields.susy V τ)
    (i j k : HookIdx) :
    cartesian (hookStar Complex.I (hookExterior F.rightHook.axial)) i j k =
      F.axisEnd k (F.lowerStar i j) := by
  let A := starTwo (exteriorTwo F.orderedCurrent)
  have h (x y : SpinSlot) :
      pauliRead k (hookStar Complex.I (hookExterior F.rightHook.axial) x y) =
        F.axisEnd k (A x y) := by
    change pauliRead k (fun z => Complex.I •
      (F.deriv z.1 z.2 (F.orderedCurrent (x.1,y.2) (y.1,x.2)) -
       F.deriv z.1 z.2 (F.orderedCurrent (y.1,x.2) (x.1,y.2)))) =
      F.axisEnd k (Complex.I •
        (F.orderedCurrent (x.1,y.2) (y.1,x.2) - F.orderedCurrent (y.1,x.2) (x.1,y.2)))
    rw [pauliRead_scale,pauliRead_sub,map_smul,map_sub,F.axis_eval,F.axis_eval]
  change _ = F.axisEnd k (readTwo A i j)
  simp only [cartesian,h,readTwo,pauliRead_map]

#print axioms XuGap.PointMultiplet.stress_lower
#print axioms XuGap.PointMultiplet.ordered_lower
#print axioms XuGap.PointMultiplet.star_lower

end XuGap
