import YM.CF.Oath.Rays
import ActualSameTagOwnerPrice
import ActualSameTagReturnP

/-! Exact long-support same-tag entry receiver. Both barO wing
receipts are the existing native Oath.pegs with the actual Bool. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open Function Filter Metric Finset Fock Pastry Scree Skye Cube Lat
open Hake Haro Urn Matrix SU Prism Prism.SameTagRisk
open scoped Topology ContDiff BigOperators Matrix
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {k:ℕ}{z:E}{n:Side}

def portPrice (b:Bool)(k':Finset (Dwell n)→ℝ)(i j:Single n):ℝ :=
  if i=j then 0 else k' {(b,i),(b,j)}

lemma rawPortPence (b:Bool)(F:E→Cipher n)(i j:Single n)
    (k':Finset (Dwell n)→ℝ)(h:Woody k (fun x=>(F x).val) z k'):
    Pence k (fun x=>portB (F x).val (b,i) (b,j)) z (portPrice b k' i j) := by
  by_cases he:i=j
  · subst j
    unfold portPrice
    simp_rw [if_pos rfl,Prism.SameTag.port_self]
    simpa using Pence.const (k:=k) z (0:ℂ)
  · unfold portPrice
    rw [if_neg he]
    have hp:‖parity (b,i) {(b,j)}‖=1:=by simp [parity]
    have hh:=(h.haveP {(b,i),(b,j)}).σ (parity (b,i) {(b,j)})
    rw [hp,one_mul] at hh
    convert hh using 1
    funext x
    simp [port_eq,he,SongF]

lemma rawCrack_price (b:Bool)(k':Finset (Dwell n)→ℝ)(x y:Rock n):
    rawCrack b k' x y = ∑ i:SU.Slot,∑ j:SU.Slot,portPrice b k' (x,i) (y,j) := by
  unfold rawCrack portPrice
  simp

-- Same ordered source coefficient, not the old mixed orbitPH.
lemma penceTriple (b:Bool)(F:E→Cipher n)(k':Finset (Dwell n)→ℝ)
    (x y:Rock n)(A B:SU.Slot→E→ℂ)(r s:ℝ)
    (h:Woody k (fun x=>(F x).val) z k')
    (hA:∀ i,Pence k (A i) z r)(hB:∀ j,Pence k (B j) z s):
    Pence k (fun t=>∑ i:SU.Slot,∑ j:SU.Slot,
      A i t*portB (F t).val (b,x,i) (b,y,j)*B j t)
      z (r*s*rawCrack b k' x y) := by
  have hp(i j:SU.Slot):Pence k
    (fun t=>A i t*portB (F t).val (b,x,i) (b,y,j)*B j t) z
    (r*portPrice b k' (x,i) (y,j)*s) :=
    Pence.twice (Pence.twice (hA i) (rawPortPence b F (x,i) (y,j) k' h)) (hB j)
  have hh:=Pence.money (p:=univ) (fun i _=>Pence.money (p:=univ) (fun j _=>hp i j))
  have hsum:(∑ i:SU.Slot,∑ j:SU.Slot,r*portPrice b k' (x,i) (y,j)*s)=
      r*s*rawCrack b k' x y := by
    rw [rawCrack_price]
    simp_rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hsum] at hh
  exact hh.germ (Eventually.of_forall fun t=>by simp [Finset.sum_apply])

end YM.CF.Oath.SameTag
