import B7ActualOldMassVacSlope432
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The original ordered Berezin coefficient with fixed physical source
rows. One affine mass derivative inserts a matrix pair in one of the
actual remaining positions, keeping every original source and sign.
No inverse is taken at zero, including singular strata. -/
noncomputable section
set_option maxHeartbeats 500000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
open Equiv Equiv.Perm

def oldWordAt (N:ℕ)(hN:N≠0)(i:ℕ):Fin N :=
  ⟨i%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩

def oldWordPairAt (N k:ℕ)(hN:N≠0)(A:OMat N)(π:Equiv.Perm (Fin N))
    (j:Fin ((N-k)/2)):ℂ :=
  A (π (oldWordAt N hN (k+2*j.val))) (π (oldWordAt N hN (k+2*j.val+1)))

def oldWordPrefix (N k:ℕ)(hN:N≠0)(f:Fin k→Fin N→ℂ)(π:Equiv.Perm (Fin N)):ℂ :=
  ((sign π:ℤ):ℂ)*(∏ j:Fin k,f j (π (oldWordAt N hN j.val)))

def oldWordSlope (N k:ℕ)(hN:N≠0)(A B:OMat N)(f:Fin k→Fin N→ℂ):ℂ :=
  (∑ π:Equiv.Perm (Fin N),oldWordPrefix N k hN f π *
    (∑ j:Fin ((N-k)/2), (∏ l∈Finset.univ.erase j,oldWordPairAt N k hN A π l) *
      oldWordPairAt N k hN B π j)) /
    ((2:ℂ)^((N-k)/2)*(Nat.factorial ((N-k)/2):ℂ))

theorem oldWord_affine_derivative (N k:ℕ)(hN:N≠0)(hk:k≤N ∧ (N-k)%2=0)
    (A B:OMat N)(f:Fin k→Fin N→ℂ):
    HasDerivAt (fun t:ℂ=>orderedWord N k (A+t • B) f)
      (oldWordSlope N k hN A B f) 0:=by
  let r:=(N-k)/2
  have he:(fun t:ℂ=>orderedWord N k (A+t • B) f)=
    (fun t:ℂ=>(∑π:Equiv.Perm (Fin N),oldWordPrefix N k hN f π *
      ∏j:Fin r,(oldWordPairAt N k hN A π j+t*oldWordPairAt N k hN B π j)) /
      ((2:ℂ)^r*(Nat.factorial r:ℂ))) :=by
    funext t
    unfold orderedWord
    rw [dif_neg hN,if_pos hk]
    rfl
  rw [he]
  have hp (π:Equiv.Perm (Fin N)):HasDerivAt
      (fun t:ℂ=>∏ j:Fin r,(oldWordPairAt N k hN A π j+t*oldWordPairAt N k hN B π j))
      (∑j:Fin r,(∏l∈Finset.univ.erase j,oldWordPairAt N k hN A π l)*oldWordPairAt N k hN B π j) 0:=by
    have hj (j:Fin r):HasDerivAt
        (fun t:ℂ=>oldWordPairAt N k hN A π j+t*oldWordPairAt N k hN B π j)
        (oldWordPairAt N k hN B π j) 0:=by
      have hl:HasDerivAt (fun t:ℂ=>t*oldWordPairAt N k hN B π j)
          (oldWordPairAt N k hN B π j) 0:=hasDerivAt_mul_const _
      exact hl.const_add _
    simpa only [zero_mul,add_zero,smul_eq_mul] using HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun j _=>hj j)
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun π _=>(hp π).const_mul (oldWordPrefix N k hN f π))).div_const _

variable {n:ℕ}[NeZero n]

def actualOldRawRetainedPairMass432 (U:Config n)(f g:Slot n→ℂ)(t:ℂ):ℂ :=
  orderedWord (slotCount n) 2
    (orderedMatrix ((charge:Op n)*overlap U)+t • orderedMatrix (charge*(1-overlap U)))
    (fun j i=>(![g,f]:Fin 2→Slot n→ℂ) j ((slotOrder n).symm i))

theorem actualOldRawRetainedPairMassReal432 (U:Config n)(f g:Slot n→ℂ)(m:ℝ):
    actualOldRawRetainedPairMass432 U f g (m:ℂ)=fieldWord U m 2 ![g,f]:=by
  unfold actualOldRawRetainedPairMass432 fieldWord majoranaMatrix massive
  rw [oldMassVac_ordered_affine]

theorem actualOldRawRetainedPairMassDerivative432 (U:Config n)(f g:Slot n→ℂ):
    HasDerivAt (actualOldRawRetainedPairMass432 U f g)
      (oldWordSlope (slotCount n) 2
        (by rw [slotCount_eq]; exact Nat.ne_of_gt (Nat.mul_pos (by decide) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne n)) _)))
        (orderedMatrix ((charge:Op n)*overlap U))
        (orderedMatrix (charge*(1-overlap U)))
        (fun j i=>(![g,f]:Fin 2→Slot n→ℂ) j ((slotOrder n).symm i))) 0 :=by
  unfold actualOldRawRetainedPairMass432
  apply oldWord_affine_derivative
  rw [slotCount_eq]
  have hn:0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h4:0<n^4:=pow_pos hn _
  constructor <;> omega

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldWord_affine_derivative
#print axioms B7ActualOldOriginalObsGauge.actualOldRawRetainedPairMassReal432
#print axioms B7ActualOldOriginalObsGauge.actualOldRawRetainedPairMassDerivative432
