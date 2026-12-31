import ActualOldSharpCutoffMarker432
import B7ActualOldUnmarkedStartupCollar432

/-! Actual original old sharp comparison scalar placed on
the literal FINAL merged K owner roster (all actual touched
positive plaquettes once). Under η≥t every new nontrivial
factor belongs to a true existing original failed face.
No division by z/k/Pfaffian, no initial-owner operator
factorization. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{K:Type}[DecidableEq K]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))
variable (R:ActualOldMergedSelectedKRoster432 D K)

def actualOldSharpMergedKScalar432
    (η z:ℝ)(U:Config n)(i:K):ℝ:=
  ∏p∈actualOldMergedKCollarRoster432 D (R.members i),actualOldSharpScalar432 η z U p

/-- Exact touched positive scalar factor partition across
the true final K keys. Includes extra untouched-in-η
collar roster p with factor1; no new owner. -/
theorem actualOldSharpMergedKTouchedProduct432
    (η z:ℝ)(U:Config n)
    (hCover:∀p:OldPlaquetteIndex n,∀hp:actualOldStartupTouched432 D.flags p,
      ∃i∈R.keys,D.owner432 p hp∈R.members i):
    (∏i∈R.keys.toFinset,actualOldSharpMergedKScalar432 D R η z U i)=
      ∏p∈actualOldStartupTouchedPlaquettes432 D,actualOldSharpScalar432 η z U p:=by
  rw [←actualOldStartupFinalTouchedCoverage432 D R hCover]
  unfold actualOldStartupFinalTouchedPlaquettes432 actualOldSharpMergedKScalar432
  rw [Finset.prod_biUnion]
  intro i hi j hj hne
  exact actualOldStartupFinalTouchedDisjoint432 D R i j
    (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) hne

/-- Localization to true touched roster when D is exactly
the actual original startup flag geometry on the SAME U.
Every physical η-failed face is t-failed and touches a
true existing original flag; all other factors are1. -/
theorem actualOldSharpMergedKScalarProduct432
    (t η z:ℝ)(ht:t≤η)(U:Config n)(r:ℕ)
    (R:ActualOldMergedSelectedKRoster432 (actualOldStartupFlagGeometry432 t U r) K)
    (hCover:∀p:OldPlaquetteIndex n,
      ∀hp:actualOldStartupTouched432 (actualOldStartupFlagGeometry432 t U r).flags p,
      ∃i∈R.keys,(actualOldStartupFlagGeometry432 t U r).owner432 p hp∈R.members i):
    (∏i∈R.keys.toFinset,
      actualOldSharpMergedKScalar432 (actualOldStartupFlagGeometry432 t U r) R η z U i)=
      actualOldSharpWeight432 η z U:=by
  rw [actualOldSharpMergedKTouchedProduct432 _ _ η z U hCover]
  unfold actualOldSharpWeight432
  apply Finset.prod_subset (Finset.subset_univ _)
  intro p _ hn
  have hη:p∉actualOldStartupFailed432 η U:=by
    intro hp
    apply hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSharpMarkedTouched432 t η ht U r p hp⟩
  simp [actualOldSharpScalar432,hη]

/-- Attach new scalar factor to the SAME already decorated
final K exterior value, including its original collar and
whole operator base. No division or reconstruction of K. -/
def actualOldSharpMergedKValue432
    (η z:ℝ)(U:Config n)(wholeK:K→OldInheritedExt432 n)(i:K):OldInheritedExt432 n:=
  (actualOldSharpMergedKScalar432 D R η z U i:ℂ) • wholeK i

def actualOldSharpMergedKProduct432
    (η z:ℝ)(U:Config n)(wholeK:K→OldInheritedExt432 n):OldInheritedExt432 n:=
  (R.keys.map (actualOldSharpMergedKValue432 D R η z U wholeK)).prod

/-- Pure central scalar distribution on an ordered list;
the original whole K coefficients never commute or
factor over their constituent initial owners. -/
private theorem actualOldSharpOrderedScalarFactor432
    (l:List K)(s:K→ℂ)(B:K→OldInheritedExt432 n):
    (l.map (fun i=>s i • B i)).prod=(l.map s).prod • (l.map B).prod:=by
  induction l with
  | nil=>simp
  | cons i l ih=>
    simp only [List.map_cons,List.prod_cons,ih,smul_mul_assoc,mul_smul_comm,mul_smul]

theorem actualOldSharpMergedKProductExact432
    (t η z:ℝ)(ht:t≤η)(U:Config n)(r:ℕ)
    (R:ActualOldMergedSelectedKRoster432 (actualOldStartupFlagGeometry432 t U r) K)
    (hCover:∀p:OldPlaquetteIndex n,
      ∀hp:actualOldStartupTouched432 (actualOldStartupFlagGeometry432 t U r).flags p,
      ∃i∈R.keys,(actualOldStartupFlagGeometry432 t U r).owner432 p hp∈R.members i)
    (wholeK:K→OldInheritedExt432 n):
    actualOldSharpMergedKProduct432 (actualOldStartupFlagGeometry432 t U r) R η z U wholeK=
      (actualOldSharpWeight432 η z U:ℂ) • (R.keys.map wholeK).prod:=by
  unfold actualOldSharpMergedKProduct432 actualOldSharpMergedKValue432
  rw [actualOldSharpOrderedScalarFactor432]
  congr 1
  simp only [←Complex.ofReal_list_prod,←List.map_map]
  rw [←Finset.prod_list_toFinset _ R.nodup]
  exact_mod_cast actualOldSharpMergedKScalarProduct432 t η z ht U r R hCover

/-- Abs bound factor <=1 per original final K key. This is
a TRUE central factor contraction, so original unchanged
whole K basis coefficient price suffices. -/
theorem actualOldSharpMergedKScalarBound432
    (η z:ℝ)(hz:0≤z∧z≤1)(U:Config n)(i:K):
    0≤actualOldSharpMergedKScalar432 D R η z U i∧actualOldSharpMergedKScalar432 D R η z U i≤1:=by
  unfold actualOldSharpMergedKScalar432
  exact ⟨Finset.prod_nonneg fun p _=>(actualOldSharpScalarBounds432 η z hz U p).1,
    Finset.prod_le_one fun p _=>(actualOldSharpScalarBounds432 η z hz U p)⟩

/-- True chosen face p in the external derivative: replace its
one scalar by b_p, with all other factors unchanged. No
division by z even at the sharp endpoint. -/
def actualOldSharpMarkedFaceFactor432
    (η z:ℝ)(U:Config n)(p q:OldPlaquetteIndex n):ℝ:=
  if q=p then (if p∈actualOldStartupFailed432 η U then 1 else 0)
  else actualOldSharpScalar432 η z U q

def actualOldSharpMergedKMarkedScalar432
    (η z:ℝ)(U:Config n)(p:OldPlaquetteIndex n)(i:K):ℝ:=
  ∏q∈actualOldMergedKCollarRoster432 D (R.members i),
    actualOldSharpMarkedFaceFactor432 η z U p q

theorem actualOldSharpMergedKMarkedOwn432
    (η z:ℝ)(U:Config n)(p:OldPlaquetteIndex n)
    (hp:p∈actualOldStartupFailed432 η U)(i:K)
    (hi:p∈actualOldMergedKCollarRoster432 D (R.members i)):
    actualOldSharpMergedKMarkedScalar432 D R η z U p i=
      ∏q∈(actualOldMergedKCollarRoster432 D (R.members i)).erase p,
        actualOldSharpScalar432 η z U q:=by
  classical
  unfold actualOldSharpMergedKMarkedScalar432
  rw [←Finset.mul_prod_erase _ _ hi]
  simp only [actualOldSharpMarkedFaceFactor432,if_pos rfl,hp,if_true,one_mul]
  apply Finset.prod_congr rfl
  intro q hq
  have hn:q≠p:=(Finset.mem_erase.mp hq).1
  simp [actualOldSharpMarkedFaceFactor432,hn]

theorem actualOldSharpMergedKMarkedAway432
    (η z:ℝ)(U:Config n)(p:OldPlaquetteIndex n)(i:K)
    (hi:p∉actualOldMergedKCollarRoster432 D (R.members i)):
    actualOldSharpMergedKMarkedScalar432 D R η z U p i=
      actualOldSharpMergedKScalar432 D R η z U i:=by
  unfold actualOldSharpMergedKMarkedScalar432 actualOldSharpMergedKScalar432
  apply Finset.prod_congr rfl
  intro q hq
  have hn:q≠p:=fun he=>hi (he ▸ hq)
  simp [actualOldSharpMarkedFaceFactor432,hn]

/-- Actual unique final owner of the genuine original marked
physical p, with every other original final K factor
unchanged. No new owner or unweighted multiplicity. -/
theorem actualOldSharpMergedKActualMarkedUnique432
    (t η:ℝ)(ht:t≤η)(U:Config n)(r:ℕ)
    (R:ActualOldMergedSelectedKRoster432 (actualOldStartupFlagGeometry432 t U r) K)
    (p:OldPlaquetteIndex n)(hp:p∈actualOldStartupFailed432 η U)
    (hCover:∀q:OldPlaquetteIndex n,
      ∀hq:actualOldStartupTouched432 (actualOldStartupFlagGeometry432 t U r).flags q,
      ∃i∈R.keys,(actualOldStartupFlagGeometry432 t U r).owner432 q hq∈R.members i):
    ∃!i:K,i∈R.keys∧p∈actualOldMergedKCollarRoster432
      (actualOldStartupFlagGeometry432 t U r) (R.members i):=
  actualOldMergedKActualMarkUnique432 _ R p
    (actualOldSharpMarkedTouched432 t η ht U r p hp)
    (hCover p (actualOldSharpMarkedTouched432 t η ht U r p hp))

/-- Whole marked scalar equals product over the true final
owner roster, and precisely original ∏ other a since b_p=1
on this genuine marked p. No arbitrary per-face law. -/
theorem actualOldSharpMergedKMarkedProduct432
    (t η z:ℝ)(ht:t≤η)(U:Config n)(r:ℕ)
    (R:ActualOldMergedSelectedKRoster432 (actualOldStartupFlagGeometry432 t U r) K)
    (hCover:∀q:OldPlaquetteIndex n,
      ∀hq:actualOldStartupTouched432 (actualOldStartupFlagGeometry432 t U r).flags q,
      ∃i∈R.keys,(actualOldStartupFlagGeometry432 t U r).owner432 q hq∈R.members i)
    (p:OldPlaquetteIndex n)(hp:p∈actualOldStartupFailed432 η U):
    (∏i∈R.keys.toFinset,actualOldSharpMergedKMarkedScalar432
      (actualOldStartupFlagGeometry432 t U r) R η z U p i)=
      actualOldSharpMarkedScalar432 η z U p:=by
  classical
  let D:=actualOldStartupFlagGeometry432 t U r
  have hPart:actualOldStartupFinalTouchedPlaquettes432 D R=actualOldStartupTouchedPlaquettes432 D:=
    actualOldStartupFinalTouchedCoverage432 D R hCover
  have hTouch:p∈actualOldStartupTouchedPlaquettes432 D:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSharpMarkedTouched432 t η ht U r p hp⟩
  have he:(∏i∈R.keys.toFinset,actualOldSharpMergedKMarkedScalar432 D R η z U p i)=
      ∏q∈actualOldStartupTouchedPlaquettes432 D,actualOldSharpMarkedFaceFactor432 η z U p q:=by
    rw [←hPart]
    unfold actualOldStartupFinalTouchedPlaquettes432 actualOldSharpMergedKMarkedScalar432
    rw [Finset.prod_biUnion]
    intro i hi j hj hn
    exact actualOldStartupFinalTouchedDisjoint432 D R i j
      (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) hn
  rw [he]
  have hAll:(∏q∈actualOldStartupTouchedPlaquettes432 D,actualOldSharpMarkedFaceFactor432 η z U p q)=
      ∏q:OldPlaquetteIndex n,actualOldSharpMarkedFaceFactor432 η z U p q:=by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro q _ hq
    have hn:q≠p:=fun h=>hq (h ▸ hTouch)
    have hη:q∉actualOldStartupFailed432 η U:=by
      intro h
      apply hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSharpMarkedTouched432 t η ht U r q h⟩
    simp [actualOldSharpMarkedFaceFactor432,hn,actualOldSharpScalar432,hη]
  rw [hAll,←Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
  simp only [actualOldSharpMarkedFaceFactor432,if_pos rfl,hp,if_true,one_mul,actualOldSharpMarkedScalar432]
  apply Finset.prod_congr rfl
  intro q hq
  simp [actualOldSharpMarkedFaceFactor432,(Finset.mem_erase.mp hq).1]

/-- Same literal ordered exterior source with one marked
physical face. New central replacement does not alter
original whole K operators, including their original
collar and all physical repair/source roles. -/
def actualOldSharpMergedKMarkedProductValue432
    (η z:ℝ)(U:Config n)(p:OldPlaquetteIndex n)
    (wholeK:K→OldInheritedExt432 n):OldInheritedExt432 n:=
  (R.keys.map fun i=>(actualOldSharpMergedKMarkedScalar432 D R η z U p i:ℂ) • wholeK i).prod

theorem actualOldSharpMergedKMarkedProductValueExact432
    (t η z:ℝ)(ht:t≤η)(U:Config n)(r:ℕ)
    (R:ActualOldMergedSelectedKRoster432 (actualOldStartupFlagGeometry432 t U r) K)
    (hCover:∀q:OldPlaquetteIndex n,
      ∀hq:actualOldStartupTouched432 (actualOldStartupFlagGeometry432 t U r).flags q,
      ∃i∈R.keys,(actualOldStartupFlagGeometry432 t U r).owner432 q hq∈R.members i)
    (p:OldPlaquetteIndex n)(hp:p∈actualOldStartupFailed432 η U)
    (wholeK:K→OldInheritedExt432 n):
    actualOldSharpMergedKMarkedProductValue432
      (actualOldStartupFlagGeometry432 t U r) R η z U p wholeK=
      (actualOldSharpMarkedScalar432 η z U p:ℂ) • (R.keys.map wholeK).prod:=by
  unfold actualOldSharpMergedKMarkedProductValue432
  rw [actualOldSharpOrderedScalarFactor432]
  congr 1
  simp only [←Complex.ofReal_list_prod,←List.map_map]
  rw [←Finset.prod_list_toFinset _ R.nodup]
  exact_mod_cast actualOldSharpMergedKMarkedProduct432 t η z ht U r R hCover p hp

theorem actualOldSharpMergedKMarkedScalarBound432
    (η z:ℝ)(hz:0≤z∧z≤1)(U:Config n)(p:OldPlaquetteIndex n)(i:K):
    0≤actualOldSharpMergedKMarkedScalar432 D R η z U p i∧
      actualOldSharpMergedKMarkedScalar432 D R η z U p i≤1:=by
  have hB:∀q:OldPlaquetteIndex n,0≤actualOldSharpMarkedFaceFactor432 η z U p q∧
      actualOldSharpMarkedFaceFactor432 η z U p q≤1:=by
    intro q
    unfold actualOldSharpMarkedFaceFactor432
    split
    · split <;> norm_num
    · exact actualOldSharpScalarBounds432 η z hz U q
  unfold actualOldSharpMergedKMarkedScalar432
  exact ⟨Finset.prod_nonneg fun q _=>(hB q).1,Finset.prod_le_one fun q _=>hB q⟩

end
end Step17Source.Occupied.Marked
