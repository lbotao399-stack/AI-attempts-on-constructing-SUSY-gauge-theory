import XuGap.PolarCurrent

/-!
# Reading the mixed primitive by two undotted spinors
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

variable {C} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}

def PointMultiplet.mixedPolar (F : PointMultiplet Z.fields.susy V τ) (u t : WeylPair) :=
  (1/2:ℂ) • F.leftHook.q t (F.rayCurrent u) -
    F.c₁ • F.rightHook.direction (F.axialState (t,conj u)) u (conj u)

theorem PointMultiplet.mixed_eval (F : PointMultiplet Z.fields.susy V τ) (u t : WeylPair) :
    F.mixedPolar u t = spinEval t (fun i => spinEval u (F.mixedB (conj u) i)) := by
  rw [PointMultiplet.mixedPolar,F.slot_ray,F.axial_eval,F.rightHook.polar_direction]
  change (1/2:ℂ) • (spinEval t F.Q) _ - _ = _
  simp only [PointMultiplet.mixedB,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul]
  module

theorem altEntry_eval (b : V) (u t : WeylPair) :
    spinEval t (fun i => spinEval u (altEntry b i)) = dottedDet u t • b := by
  simp [spinEval,altEntry,dottedDet]
  module

theorem PointMultiplet.slot_eval (F : PointMultiplet Z.fields.susy V τ)
    (u z d : WeylPair) (b : V) (i k : Fin 2) :
    spinEval d (fun j => F.slotB (conj u) z b i (spinUnit j) k) =
      F.slotB (conj u) z b i d k := by
  simp [spinEval,PointMultiplet.slotB,dottedDet,spinUnit,Pi.single_apply]
  module

#print axioms XuGap.PointMultiplet.mixed_eval
#print axioms XuGap.altEntry_eval
#print axioms XuGap.PointMultiplet.slot_eval

end XuGap
