import Step05ActualNativeLaurentDivisionWeighted432

/-! Absolute true numbered Laurent partial-axis source roster before
any equal-output grouping; actual monomial division consumes one
moment and a strictly smaller width. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNativeLaurentPartialRosterWeighted432 {k:ℕ}(q:Fin k×Fin 4)
    (C:ActualStationaryLaurentExponent432 k→ℝ)(η η':ℝ)(hη':0≤η')(hη:η'<η)
    (hC:Summable (fun n=>rawTopNativeLaurentWeight432 η n*|C n|)):
    let F:=fun p:ActualStationaryLaurentDivisionKey432 k q=>rawTopNativeLaurentWeight432 η' p.1*|C p.1|
    Summable F∧∑'p,F p≤(η-η')⁻¹*∑'n,rawTopNativeLaurentWeight432 η n*|C n|:=by
  intro F
  let M:=fun n:ActualStationaryLaurentExponent432 k=>(η-η')⁻¹*(rawTopNativeLaurentWeight432 η n*|C n|)
  have hM:Summable M:=hC.mul_left _
  have hF0(p):0≤F p:=by unfold F rawTopNativeLaurentWeight432;positivity
  have hInner(n:ActualStationaryLaurentExponent432 k):
      (∑j:Fin ((n q).natAbs),F ⟨n,j⟩)≤M n:=by
    calc
      _=((n q).natAbs:ℝ)*(rawTopNativeLaurentWeight432 η' n*|C n|):=by simp [F,nsmul_eq_mul]
      _≤(rawTopNativeLaurentLength432 n:ℝ)*(rawTopNativeLaurentWeight432 η' n*|C n|):=
        mul_le_mul_of_nonneg_right (by exact_mod_cast rawTopNativeLaurentCoordinateLength432 n q) (by unfold rawTopNativeLaurentWeight432;positivity)
      _≤M n:=by
        unfold M rawTopNativeLaurentWeight432
        have h:=mul_le_mul_of_nonneg_right (actualLaurentDivisionWidth432 η η' (rawTopNativeLaurentLength432 n) hη) (abs_nonneg (C n))
        simpa only [mul_assoc] using h
  have hInnerS:Summable (fun n:ActualStationaryLaurentExponent432 k=>∑'j:Fin ((n q).natAbs),F ⟨n,j⟩):=
    Summable.of_nonneg_of_le (fun _=>tsum_nonneg (fun _=>hF0 _))
      (fun n=>by simpa only [tsum_fintype] using hInner n) hM
  have hF:Summable F:=(summable_sigma_of_nonneg hF0).mpr ⟨fun _=> (hasSum_fintype _).summable,hInnerS⟩
  refine ⟨hF,?_⟩
  rw [hF.tsum_sigma' (fun _=> (hasSum_fintype _).summable)]
  exact (hInnerS.tsum_le_tsum (fun n=>by simpa only [tsum_fintype] using hInner n) hM).trans_eq
    (by unfold M;rw [tsum_mul_left])
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLaurentPartialRosterWeighted432
