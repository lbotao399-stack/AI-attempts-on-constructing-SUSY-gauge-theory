import XuGap.TerminalScale
import XuGap.LowWords
import XuGap.MeasuredMotion

/-!
# Transfer estimate for the actual odd endpoint W at separation E⁻¹

Both norm and strict vacuum clauses of the shell estimate are included.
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

variable {C} {s a d b : V} {u : WeylPair} {χ : CompactTransfer} {v : Momentum} {R S : ℝ}
  (hx : x ≠ 0) (hs : LowComponent C false s 2) (ha : LowComponent C true a (5/2))
  (hd : LowComponent C true d (5/2)) (hb : LowComponent C false b 3)

include hx hs in
theorem MultipletChart.endpointW (ha : LowComponent C true (F.rayCurrent u) (5/2))
    (p : TransferPatch χ v R) :
    ShellEstimate J.interior (Z.fields.vacuum : H) S (7/2) (3/2)
      (C.outerW χ x s u) := by
  apply (uniformW hx hs ha).far (W := C.lineW x s (F.rayCurrent u)) p
  intro e
  simp only [magnify,one_mul]

#print axioms XuGap.MultipletChart.endpointW

end XuGap
