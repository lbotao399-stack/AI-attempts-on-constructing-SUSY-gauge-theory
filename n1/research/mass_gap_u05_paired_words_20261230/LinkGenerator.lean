import PairedWords.LinkInvolution

/-! There is no residual sign at the seam, including for the two sites directly across it. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] (a : Fin 4)

theorem reflected_row (x : Site n) (α : Fin 4) (c : Fin 3) :
    row (mirT a (x,α,c)) =
      rsgn a x • ∑ β, Γ a α β • FreeAlgebra.ι ℂ (rsite a x, β,c) := by
  have e (j : Slot n) : mirT a (x,α,c) j = rsgn a x *
      ∑ β, Γ a α β * (1 : Op n) (rsite a x,β,c) j := by
    simpa only [mul_one] using mirT_mul a (1 : Op n) x α c j
  simp only [LatticeGap.row,e,mul_smul,Finset.sum_smul,← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp [← Finset.smul_sum,Matrix.one_apply,ite_smul]

theorem translated_slot (x : Site n) (α : Fin 4) (c : Fin 3) :
    (LatticeMove.translate (minusUnit a)).sub (FreeAlgebra.ι ℂ (rsite a x,α,c)) =
      rsgn a x • FreeAlgebra.ι ℂ (reflect a x,α,c) := by
  have hl (τ : Move n) (i : Slot n) :
      τ.sub (FreeAlgebra.ι ℂ i) = τ.sgn i.1 • FreeAlgebra.ι ℂ (τ.site i.1,i.2) :=
    FreeAlgebra.lift_ι_apply _ _
  simp only [hl,one_site,one_sign,rsign_on_site]

theorem link_slot (x : Site n) (α : Fin 4) (c : Fin 3) :
    linkStar a (FreeAlgebra.ι ℂ (x,α,c)) =
      ∑ β, Γ a α β • FreeAlgebra.ι ℂ (reflect a x,β,c) := by
  simp only [link_apply,mir_ι,reflected_row,map_smul,map_sum,translated_slot,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm (rsgn a x),smul_smul]
  have e : rsgn a x * rsgn a x = 1 := by unfold rsgn; split <;> simp
  rw [smul_smul,mul_assoc,e,mul_one]

#print axioms PairedWords.reflected_row
#print axioms PairedWords.translated_slot
#print axioms PairedWords.link_slot

end PairedWords
end
