import XuGap.ActualStationaryAPSpinCocycle948

/-! Original periodic and antiperiodic stationary coefficient
comparison. On an open path strip the sign of a shortest physical
lift; any different winding costs at least half the side. Closed
paths cost a full side. No loss of the actual winding labels. -/
noncomputable section
namespace XuGap.ActualStationaryAntiperiodicArithmetic948
open scoped BigOperators
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight

theorem mismatch_length (n:ℕ) (r s:Index)
    (h:∀ i,(r i:ZMod n)=(s i:ZMod n)) (hne:r≠s):
    n≤ indexNatLength r+indexNatLength s:=by
  have hex:∃ i,r i≠s i:=by
    by_contra! hh
    exact hne (funext hh)
  obtain ⟨i,hi⟩:=hex
  obtain ⟨k,hk⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub (r i) (s i) n).mp (h i)
  have hk0:k≠0:=by
    intro hh
    rw [hh,mul_zero,sub_eq_zero] at hk
    exact hi hk.symm
  have h1:1≤k.natAbs:=by omega
  have hb:n≤(s i-r i).natAbs:=by
    rw [hk,Int.natAbs_mul,Int.natAbs_ofNat]
    exact Nat.le_mul_of_pos_right n (by omega)
  have hc:(s i-r i).natAbs≤ (s i).natAbs+(r i).natAbs:=by
    rw [sub_eq_add_neg]
    exact (Int.natAbs_add_le _ _).trans_eq (by rw [Int.natAbs_neg])
  have hr:(r i).natAbs≤ indexNatLength r:=by unfold indexNatLength; exact Finset.single_le_sum (f:=fun j : Fin 4 => (r j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hs:(s i).natAbs≤ indexNatLength s:=by unfold indexNatLength; exact Finset.single_le_sum (f:=fun j : Fin 4 => (s j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem open_mismatch (n:ℕ) (r s:Index) (h:∀ i,(r i:ZMod n)=(s i:ZMod n))
    (hne:r≠s) (hs:indexNatLength s≤ indexNatLength r):
    n≤ 2*indexNatLength r:=by
  have hh:=mismatch_length n r s h hne
  omega

theorem closed_mismatch (n:ℕ) (r:Index) (h:∀ i,(r i:ZMod n)=0) (hr:r≠0):
    n≤ indexNatLength r:=by
  have h0:∀ i,(r i:ZMod n)=((0:Index) i:ZMod n):=by simpa using h
  have hh:=mismatch_length n r 0 h0 hr
  simpa [indexNatLength] using hh

end XuGap.ActualStationaryAntiperiodicArithmetic948
end
#print axioms XuGap.ActualStationaryAntiperiodicArithmetic948.mismatch_length
#print axioms XuGap.ActualStationaryAntiperiodicArithmetic948.open_mismatch
#print axioms XuGap.ActualStationaryAntiperiodicArithmetic948.closed_mismatch
