import XuGap.MixedPolar

/-!
# The general curl on an arbitrary null test vector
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

theorem spinEval_interchange {f : Fin 2 → Fin 2 → V} (u t : WeylPair) :
    spinEval t (fun i => spinEval u (f i)) =
      spinEval u (fun j => spinEval t (fun i => f i j)) := by
  simp only [spinEval]
  module

theorem PointMultiplet.column_eval (F : PointMultiplet Z.fields.susy V τ)
    (u z d : WeylPair) (b : V) (i : Fin 2) :
    spinEval d (F.columnB u z b i) =
      spinEval u (F.slotB (conj u) z b i d) := by
  unfold PointMultiplet.columnB
  rw [spinEval_interchange]
  simp only [F.slot_eval]

theorem PointMultiplet.primitive_symmetric_ray (F : PointMultiplet Z.fields.susy V τ)
    (u z t : WeylPair) (b : V) :
    F.velocityB u z b (spinRay t) =
      dottedDet (conj t) z • dottedDet u t • b +
        dottedDet (conj u) (conj t) • F.mixedPolar u t := by
  change cartRead (fun x => F.columnB u z b x.1 x.2) _ = _
  rw [cartRead_ray,F.mixed_eval,← altEntry_eval b u t]
  change spinEval t (fun i => spinEval (conj t) (F.columnB u z b i)) = _
  simp only [F.column_eval]
  simp only [spinEval,PointMultiplet.slotB]
  module

#print axioms XuGap.spinEval_interchange
#print axioms XuGap.PointMultiplet.column_eval
#print axioms XuGap.PointMultiplet.primitive_symmetric_ray

end XuGap
