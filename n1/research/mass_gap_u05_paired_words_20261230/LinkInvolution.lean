import PairedWords.OneSign
import LatticeMove.ReflectPoly

/-! Order reversal, conjugation and spin transport on the physical free algebra. -/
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

def linkStar (a : Fin 4) : Obs n →ₛₗ[starRingEnd ℂ] Obs n :=
  ((LatticeMove.translate (minusUnit a)).sub.toLinearMap.comp (mir (mirT a)))

theorem link_apply (P : Obs n) :
    linkStar a P = (LatticeMove.translate (minusUnit a)).sub (mir (mirT a) P) := rfl

theorem link_one : linkStar a (1 : Obs n) = 1 := by
  rw [link_apply,mir_one,map_one]

theorem link_scalar (z : ℂ) :
    linkStar a (algebraMap ℂ (Obs n) z) = algebraMap ℂ (Obs n) (star z) := by
  rw [link_apply,mir_scalar,AlgHom.commutes]

theorem link_product (P Q : Obs n) : linkStar a (P * Q) = linkStar a Q * linkStar a P := by
  rw [link_apply,mir_mul,map_mul]
  rfl

theorem link_list (l : List (Obs n)) : linkStar a l.prod = (l.reverse.map (linkStar a)).prod := by
  induction l with
  | nil => exact link_one a
  | cons p l ih => rw [List.prod_cons,link_product,ih]; simp

theorem link_poly (h : EvenBox n) (b : ℝ) (U : Config n) {x : Site n}
    (hx : ¬low a x) (P : Raw) :
    linkStar a (polyAt b (mirror a U) x P) =
      polyAt b U (reflect a x) (LatticeDag.Symmetry.refl a P) := by
  have hr : rsgn a (rsite a x) = 1 := by
    rw [rsign_on_site,rsgn,if_neg]
    have := h.size
    unfold low at hx
    omega
  have hs : (LatticeMove.translate (minusUnit a)).sgn (rsite a x) = 1 :=
    (one_sign a _).trans hr
  rw [← one_site a x,Move.polyAt_site _ _ _ _ hs,polyAt_refl a _ _ hr,rsite_rsite,one_link,link_apply]

#print axioms PairedWords.linkStar
#print axioms PairedWords.link_apply
#print axioms PairedWords.link_one
#print axioms PairedWords.link_scalar
#print axioms PairedWords.link_product
#print axioms PairedWords.link_list
#print axioms PairedWords.link_poly

end PairedWords
end
