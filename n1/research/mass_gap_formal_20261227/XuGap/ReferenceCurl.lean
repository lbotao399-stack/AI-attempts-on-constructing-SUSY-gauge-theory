import XuGap.OrientedMatch

/-!
# The input curl in the reference spin frame

The coefficient c₁ is kept inside the smear calculation. In particular
no nonzero assumption on a bare point normalization has to be added.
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

theorem PointMultiplet.reference_curl (F : PointMultiplet Z.fields.susy V τ) :
    F.deriv 1 0 (F.c₁ • F.bar 0 (F.J 0 0)) -
      F.deriv 0 0 (F.c₁ • F.bar 0 (F.J 1 0)) = F.bar 1 F.Bstar := by
  apply F.detects
  intro t p
  cases p
  · simp [F.hd,F.hbar,F.hJ,F.hEven]
  have k : F.c₁ = (F.fz t).c₁ := by rw [FZ.c₁,F.common]; rfl
  simpa only [map_sub,F.hd,map_smul,F.hbar,F.hJ,Bool.not_true,Bool.false_eq_true,if_false,
    FZ.curl,FZ.a,k] using F.curl t

theorem PointMultiplet.special_anchor (F : PointMultiplet Z.fields.susy V τ) :
    F.Special (spinUnit 0) (spinUnit 1) F.Bstar := by
  simpa [PointMultiplet.Special,PointMultiplet.slotA,PointMultiplet.rightHook,
    HookFrame.p,HookFrame.q,HookFrame.j,spinEval,spinUnit] using F.reference_curl

theorem dottedDet_opposite (h : spinRay u 0 = 1) :
    dottedDet u (conj (oppositeColumn u)) = 1 := by
  have e := congrArg conj (oppositeColumn_det h)
  simpa [dottedDet] using e

#print axioms XuGap.PointMultiplet.reference_curl
#print axioms XuGap.PointMultiplet.special_anchor
#print axioms XuGap.dottedDet_opposite

end XuGap
