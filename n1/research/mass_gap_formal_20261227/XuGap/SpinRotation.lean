import XuGap.ReferenceCurl

/-!
# The determinant in the change of spin axes

Only the transformation of the current and its first translation
and charge slots is needed here.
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

variable {C} {p : Bool} {v w : V}

variable {u z d : WeylPair}

def spinAxes (u : WeylPair) : Fin 2 → WeylPair := ![u,conj (oppositeColumn u)]

theorem spinExterior (D : Fin 2 → Module.End ℂ V) (Y : Fin 2 → V)
    (h : dottedDet u z = 1) :
    spinEval z D (spinEval u Y) - spinEval u D (spinEval z Y) =
      D 1 (Y 0) - D 0 (Y 1) := by
  calc
    _ = dottedDet u z • (D 1 (Y 0) - D 0 (Y 1)) := by
      simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,dottedDet]
      module
    _ = _ := by rw [h,one_smul]

structure ColumnRotation (F : PointMultiplet Z.fields.susy V τ) (u : WeylPair)
    (M : Module.End ℂ V) : Prop where
  derivative : ∀ i v, M (F.deriv i 0 v) =
    spinEval (spinAxes u i) (fun k => F.rightHook.p k (conj u)) (M v)
  current : ∀ i, M (F.J i 0) =
    spinEval (spinAxes u i) (fun k => F.rightHook.j k (conj u))
  charge : ∀ v, M (F.bar 0 v) = F.rightHook.q (conj u) (M v)

variable {M : Module.End ℂ V} (h : ColumnRotation F u M)

include h in
theorem ColumnRotation.first (i : Fin 2) :
    M (F.c₁ • F.bar 0 (F.J i 0)) =
      spinEval (spinAxes u i) (fun k => F.slotA (conj u) k (conj u)) := by
  rw [map_smul,h.charge,h.current]
  simp only [spinEval,PointMultiplet.slotA,map_add,map_smul]
  module

include h in
theorem ColumnRotation.special (hu : spinRay u 0 = 1)
    (e : ∀ v, M (F.bar 1 v) = F.rightHook.q (oppositeColumn u) (M v)) :
    F.Special (conj u) (oppositeColumn u) (M F.Bstar) := by
  have r := congrArg M F.reference_curl
  rw [map_sub,h.derivative,h.derivative,h.first,h.first,e] at r
  exact (spinExterior _ (fun k => F.slotA (conj u) k (conj u))
    (dottedDet_opposite hu)).symm.trans r

#print axioms XuGap.spinExterior
#print axioms XuGap.ColumnRotation.first
#print axioms XuGap.ColumnRotation.special

end XuGap
