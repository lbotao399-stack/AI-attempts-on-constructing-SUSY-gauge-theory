import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Arithmetic support for actual monotone replica crossings.
No lattice geometry assumed here: one crossing congruence per
length-L block, and the mixed displacement length bound. -/
namespace Paper
noncomputable section

theorem actualPaperCongruenceIndicesCount432(L a c:ℕ)(hL:0<L):
    ((Finset.range a).filter (fun k=>L∣c+k+1)).card≤a/L+1:=by
  classical
  let S:=(Finset.range a).filter (fun k=>L∣c+k+1)
  have hf:Set.MapsTo (fun k:ℕ=>k/L) (S:Set ℕ) (Finset.range (a/L+1):Set ℕ):=by
    intro k hk
    have hk':k<a:=Finset.mem_range.mp (Finset.mem_filter.mp (show k∈S from hk)).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hk'.le))
  have hi:(S:Set ℕ).InjOn (fun k:ℕ=>k/L):=by
    intro k hk l hl he
    have hd₁:L∣c+k+1:=(Finset.mem_filter.mp (show k∈S from hk)).2
    have hd₂:L∣c+l+1:=(Finset.mem_filter.mp (show l∈S from hl)).2
    have hmod:c+k+1 ≡ c+l+1 [MOD L]:=by
      change (c+k+1)%L=(c+l+1)%L
      rw [Nat.dvd_iff_mod_eq_zero.mp hd₁,Nat.dvd_iff_mod_eq_zero.mp hd₂]
    have hmod':k≡l [MOD L]:=Nat.ModEq.add_left_cancel' (c+1)
      (by convert hmod using 1 <;> omega)
    have hr:k%L=l%L:=hmod'
    change k/L=l/L at he
    have hkD:=Nat.mod_add_div k L
    have hlD:=Nat.mod_add_div l L
    rw [he,hr] at hkD
    omega
  simpa [S] using (Finset.card_le_card_of_injOn (fun k:ℕ=>k/L) hf hi)

theorem actualPaperMixedAxisLengthDivArithmetic432(L:ℕ)(hL:0<L)(z r:ℤ)(hr:r.natAbs<L):
    ((L:ℤ)*z-r).natAbs/L≤z.natAbs:=by
  have hlen:((L:ℤ)*z-r).natAbs≤L*z.natAbs+r.natAbs:=by
    simpa [sub_eq_add_neg,Int.natAbs_mul] using Int.natAbs_add_le ((L:ℤ)*z) (-r)
  have ht:((L:ℤ)*z-r).natAbs<L*(z.natAbs+1):=by
    rw [Nat.mul_succ]
    omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).2 (by simpa [Nat.mul_comm] using ht))

end
end Paper
#print axioms Paper.actualPaperCongruenceIndicesCount432
#print axioms Paper.actualPaperMixedAxisLengthDivArithmetic432
