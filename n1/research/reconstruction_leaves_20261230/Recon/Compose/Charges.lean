import Recon.Stmt.Charges
import LatticeDag.Split.Charges.Supply

/-! # The leaf `ChargesFromLabels` from its nodes -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Sectors

namespace Recon.Charge

/-- The leaf from the last nodes. `VaryBound` is proved from N2 to N5, and N2 uses N1. -/
theorem chargesFromLabels_of (adj : VaryAdjoint) (bound : VaryBound) (ext : ExtendVary) (rule : VaryRule) (all : AdjointAll) :
    LatticeDag.Action.ChargesFromLabels := by
  intro T f r i odd mixed star total
  have v : Vars T := ⟨f, r, i, odd, mixed, star, total⟩
  choose C C0 b using bound T v
  choose Q hQ using fun α => ext T f r (T.δ α) (C α) (C0 α) fun k X hX => (b α k X hX).1
  choose Qb hQb using fun α => ext T f r (T.δb α) (C α) (C0 α) fun k X hX => (b α k X hX).2
  exact ⟨Q, Qb, fun α => all T f _ _ _ _ (hQ α) (hQb α) (adj T v α), fun α => ⟨(rule T f _ _ (hQ α)).1, (rule T f _ _ (hQb α)).1⟩,
    fun α V h => ⟨(rule T f _ _ (hQ α)).2 V h, (rule T f _ _ (hQb α)).2 V h⟩⟩

end Recon.Charge
#print axioms Recon.Charge.chargesFromLabels_of
