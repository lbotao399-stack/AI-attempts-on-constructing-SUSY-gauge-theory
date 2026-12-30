import PairedWords.Patch
import LatticeMove.ReflectField

/-! Express the link reflection as the one-site translate of the site reflection. -/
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

def minusUnit (a : Fin 4) : Fin 4 → ℤ := fun b => if b = a then -1 else 0

theorem rev_fin (i : Fin n) : -i + -1 = i.rev := by
  have e : i.rev.val + (i.val + 1) = n := by rw [Fin.val_rev]; omega
  have he : i.rev + (i + 1) = 0 := by
    have p := congrArg (fun k : ℕ => (k : Fin n)) e
    simpa only [Nat.cast_add,Nat.cast_one,cast_value,Fin.natCast_self] using p
  rw [← neg_add]
  exact (eq_neg_of_add_eq_zero_left he).symm

theorem one_site (x : Site n) :
    (LatticeMove.translate (minusUnit a)).site (rsite a x) = reflect a x := by
  apply LatticeMove.site_ext
  intro ν
  change coord (shiftSite _ (rsite a x)) ν = _
  rw [coord_shift,coord_rsite,coord_reflect,class_cast,minusUnit]
  by_cases e : ν = a
  · subst ν; simp [rev_fin]
  · simp [e,Ne.symm e]

theorem one_link (U : Config n) :
    rcfg a ((LatticeMove.translate (minusUnit a)).cfg U) = mirror a U := by
  funext e
  rcases e with ⟨x,ν⟩
  by_cases h : ν = a
  · subst ν
    rw [rcfg_self,mirror_normal,← rsite_step_self]
    simp only [Move.cfg,one_site,back]
  · rw [rcfg_other h,mirror_tangent _ _ _ h]
    simp only [Move.cfg,one_site]

#print axioms PairedWords.minusUnit
#print axioms PairedWords.rev_fin
#print axioms PairedWords.one_site
#print axioms PairedWords.one_link

end PairedWords
end
