import ActualOldRetainedMarkedPairFactor432
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
set_option maxHeartbeats 500000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Equiv Equiv.Perm
open scoped Matrix BigOperators

theorem actual_ordered_two_mass_mark432 (r:ℕ)(A B:OMat ((r+2)*2))
    (f g:Fin ((r+2)*2)→ℂ):
    HasDerivAt (fun t:ℂ=>orderedWord ((r+2)*2) 2 (A+t • B) ![f,g])
      ((∑π:Equiv.Perm (Fin ((r+2)*2)),retainedMarkedTerm432 r A B f g π 0) /
        (2 * ((2:ℂ)^r*(Nat.factorial r:ℂ)))) 0:=by
  have he:(fun t:ℂ=>orderedWord ((r+2)*2) 2 (A+t • B) ![f,g])=
      (fun t:ℂ=>(∑π:Equiv.Perm (Fin ((r+2)*2)),retainedPrefix432 r f g π *
        ∏j:Fin (r+1),(pairAt (r+2) A π j.succ+t*pairAt (r+2) B π j.succ))/
        ((2:ℂ)^(r+1)*(Nat.factorial (r+1):ℂ))) :=by
    funext t
    rw [actual_ordered_two_firstPair (r+1)]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    unfold firstPairSourceTerm retainedPrefix432
    rw [product_erase_zero_succ]
    rfl
  rw [he]
  have hp (π:Equiv.Perm (Fin ((r+2)*2))): HasDerivAt
      (fun t:ℂ=>∏j:Fin (r+1),(pairAt (r+2) A π j.succ+t*pairAt (r+2) B π j.succ))
      (∑j:Fin (r+1),(∏l∈Finset.univ.erase j,pairAt (r+2) A π l.succ)*
        pairAt (r+2) B π j.succ) 0:=by
    have hj (j:Fin (r+1)):HasDerivAt
        (fun t:ℂ=>pairAt (r+2) A π j.succ+t*pairAt (r+2) B π j.succ)
        (pairAt (r+2) B π j.succ) 0:=
      (hasDerivAt_mul_const _).const_add _
    simpa only [zero_mul,add_zero,smul_eq_mul] using
      HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun j _=>hj j)
  have hd := (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun π _=>(hp π).const_mul (retainedPrefix432 r f g π))).div_const
      ((2:ℂ)^(r+1)*(Nat.factorial (r+1):ℂ))
  have heq : ((∑π:Equiv.Perm (Fin ((r+2)*2)),retainedMarkedTerm432 r A B f g π 0) /
      (2 * ((2:ℂ)^r*(Nat.factorial r:ℂ)))) =
      (∑π:Equiv.Perm (Fin ((r+2)*2)), retainedPrefix432 r f g π *
         ∑j:Fin (r+1),(∏l∈Finset.univ.erase j,pairAt (r+2) A π l.succ)*
          pairAt (r+2) B π j.succ) /
      ((2:ℂ)^(r+1)*(Nat.factorial (r+1):ℂ)) := by
    simp_rw [Finset.mul_sum]
    have hh : (∑π:Equiv.Perm (Fin ((r+2)*2)),∑j:Fin (r+1),
      retainedPrefix432 r f g π * ((∏l∈Finset.univ.erase j,pairAt (r+2) A π l.succ)*
          pairAt (r+2) B π j.succ)) =
      ∑π:Equiv.Perm (Fin ((r+2)*2)),∑j:Fin (r+1),retainedMarkedTerm432 r A B f g π j :=by
      apply Finset.sum_congr rfl; intro π _
      apply Finset.sum_congr rfl; intro j _
      unfold retainedMarkedTerm432
      ac_rfl
    rw [hh,retainedMarked_factor432,pow_succ,Nat.factorial_succ,Nat.cast_mul]
    have hr:((r+1:ℕ):ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero r
    have hf:(Nat.factorial r:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero r
    have h2:(2:ℂ)^r≠0:=pow_ne_zero _ (by norm_num)
    field_simp [hr,hf,h2]
    <;> ring
  rw [heq]
  exact hd

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_ordered_two_mass_mark432
