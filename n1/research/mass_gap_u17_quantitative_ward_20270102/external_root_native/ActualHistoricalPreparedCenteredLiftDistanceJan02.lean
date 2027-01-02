import ActualHistoricalPreparedShortLiftMassJan02

/-! The original prepared short lift is a shortest signed
coordinate representative, with both equal-distance signs at a
genuine half-period tie. This pays the original second slot
moment using the actual periodic distance, not a new lift size. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualHistoricalShortCenteredLiftAbsJan02(x y:Site n)
    (c:ActualOldShortTieChoice432 x y)(i:Fin 4):
    |(actualOldShortCenteredLift432 x y c i:ℝ)|=
      (min (actualOldShortResidue432 x y i) (n-actualOldShortResidue432 x y i):ℝ):=by
  let r:=actualOldShortResidue432 x y i
  have hr:r<n:=by
    unfold r actualOldShortResidue432
    exact ZMod.val_lt _
  change |((if n<2*r∨c.val i=true then (r:ℤ)-(n:ℤ) else (r:ℤ)):ℝ)|=
    (min r (n-r):ℝ)
  split
  · next h=>
    have hh:n≤2*r:=by
      rcases h with hlt|ht
      · omega
      · have hTie:=c.property i ht
        change 2*r=n at hTie
        omega
    have hmin:n-r≤r:=by omega
    have hle:(r:ℝ)≤n:=by exact_mod_cast hr.le
    rw [min_eq_right hmin,Nat.cast_sub hr.le]
    push_cast
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · next h=>
    have hh:2*r≤n:=by omega
    have hmin:r≤n-r:=by omega
    rw [min_eq_left hmin]
    simp

/-- Any actual periodic max-distance bound for these two
physical sites bounds their full centered path's L1 length
by four times it, for every true tie choice. -/
theorem actualHistoricalShortCenteredLiftL1LeJan02(x y:Site n)
    (c:ActualOldShortTieChoice432 x y)(D:ℝ)
    (hD:∀i:Fin 4,(min (actualOldShortResidue432 x y i)
      (n-actualOldShortResidue432 x y i):ℝ)≤D):
    actualHistoricalLiftL1Jan02 (actualOldShortCenteredLift432 x y c)≤4*D:=by
  unfold actualHistoricalLiftL1Jan02
  calc
    _≤∑i:Fin 4,D:=Finset.sum_le_sum (fun i _=>
      (actualHistoricalShortCenteredLiftAbsJan02 x y c i).trans_le (hD i))
    _=_:=by simp

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalShortCenteredLiftAbsJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalShortCenteredLiftL1LeJan02
