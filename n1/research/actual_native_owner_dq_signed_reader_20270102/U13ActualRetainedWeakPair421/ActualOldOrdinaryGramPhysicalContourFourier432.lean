import ActualOldOrdinaryGramPhysicalContour432
import ActualOldOrdinaryGramPhysicalUniformSeam432
import ActualOldOrdinaryGramPhysicalAnalytic432
import ActualOldOrdinaryComplexCoverDecay432
/-! Actual old reconstructed mixed physical Gram−ζ continuous
Fourier corrector. Uniform per-J contour, exact physical matrix,
true overlap seam and holomorphy, scalar bound D_J L² exp(−c_J|d|/L²).
Not a fitted inverse or discrete p=0 substitution. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 2000000
def actualOldOrdinaryHistoryContourFourier432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)
    (i j:ActualOldOrdinaryCompression432 s.L)(d:LiftVector):ℂ:=
  actualPhysicalScalarComplexCoeff432 (fun p=>
    (actualOldOrdinaryHistoryCellGramLiteral432 s tail (actualHistoryRealEmbed432 p)-ζ•1)⁻¹ i j) d
theorem actualOldOrdinaryGramPhysicalContourFourier432(J:ℕ):
  ∃η M K:ℝ,0<η ∧ 0<M ∧ 0<K ∧
    ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(t:ℝ)(i j:ActualOldOrdinaryCompression432 s.L)(d:LiftVector),
      let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
      let lo:=((C*(s.L:ℝ))⁻¹)^2
      let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
      ‖actualOldOrdinaryHistoryContourFourier432 s tail ζ i j d‖≤
        K*(s.L:ℝ)^2*Real.exp (-(η/(s.L:ℝ)^2)*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  obtain ⟨ηI,M,K,hηI,hM,hK,hInv⟩:=actualOldOrdinaryGramPhysicalContour432 J
  obtain ⟨ηS,hηS,hSeam⟩:=actualOldOrdinaryGramPhysicalUniformSeam432 J
  obtain ⟨w,B,hw,hwπ,hB,hA⟩:=actualOldOrdinaryGramAliasStripUpper432 J
  let η:=min ηI (min ηS w)
  have hη:0<η:=lt_min hηI (lt_min hηS hw)
  have hηI':η≤ηI:=min_le_left _ _
  have hηS':η≤ηS:=(min_le_right _ _).trans (min_le_left _ _)
  have hηw:η≤w:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η/2,M,K,by positivity,hM,hK,?_⟩
  intro s tail hJ hAd hm hodd t i j d
  let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
  let L:ℝ:=s.L
  let lo:=((C*L)⁻¹)^2
  let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
  let ρ:=η/L^2
  let A:=actualOldOrdinaryHistoryCellGramLiteral432 s tail
  let Z:=fun p=>A p-ζ•1
  have hL:0<L:=by change 0<(s.L:ℝ);exact_mod_cast s.hL
  have hL1:1≤L:=by change 1≤(s.L:ℝ);exact_mod_cast (show 1≤s.L by have h:=s.hL;omega)
  have hL2:1≤L^2:=by nlinarith
  have hρ:0<ρ:=by unfold ρ;positivity
  have hρI:ρ≤ηI/L^2:=div_le_div_of_nonneg_right hηI' (sq_nonneg _)
  have hρS:ρ≤ηS:=(div_le_self hη.le hL2).trans hηS'
  have hρw:ρ≤w:=(div_le_self hη.le hL2).trans hηw
  have hsub(v:ℝ)(hv:ρ≤v):actualHistoryComplexBox432 ρ⊆actualHistoryComplexBox432 v:=fun p hp k=>
    ⟨(hp k).1.trans_le (by linarith),(hp k).2.trans_le hv⟩
  have hUnit(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 ρ):IsUnit (Z p):=
    (hInv s tail hJ hAd hm hodd t p (hsub _ hρI hp)).1
  have hAphys(i j):DifferentiableOn ℂ (fun p=>A p i j) (actualHistoryComplexBox432 ρ):=
    (actualOldOrdinaryGramPhysicalAnalytic432 s tail (hodd s (List.mem_cons_self ..))
      (actualHistoryComplexBox432 w) (hA s tail hJ hAd hm hodd).1 i j).mono (hsub w hρw)
  have hZ(i j):DifferentiableOn ℂ (fun p=>Z p i j) (actualHistoryComplexBox432 ρ):=by
    exact (hAphys i j).sub (differentiableOn_const ((ζ•(1:Matrix (ActualOldOrdinaryCompression432 s.L) (ActualOldOrdinaryCompression432 s.L) ℂ)) i j))
  have hAnal:=actualOldOrdinaryGramInverseAnalytic432 Z (actualHistoryComplexBox432 ρ) hZ hUnit i j
  have hS:ActualPhysicalScalarLocalSeam432 (fun p=>(Z p)⁻¹ i j) ρ:=by
    intro p axis hp hp'
    have he:=hSeam s tail hJ hAd hm hodd p axis (hsub _ hρS hp) (hsub _ hρS hp')
    change (A (actualHistoryMomentumTranslate432 p (Pi.single axis 1))-ζ•1)⁻¹ i j=(A p-ζ•1)⁻¹ i j
    have hEq:A (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=A p:=he
    rw [hEq]
  have hCap(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 ρ):‖(Z p)⁻¹ i j‖≤K*L^2:=
    (actualOldOrdinaryGramEntryOperator432 _ i j).trans (hInv s tail hJ hAd hm hodd t p (hsub _ hρI hp)).2
  have hh:=actualOldOrdinaryComplexCoverDecay432 (fun p=>(Z p)⁻¹ i j)
    (ρ/2) ρ (K*L^2) (by positivity) (by linarith) (by positivity) hAnal hS hCap d
  have hr:ρ/2=(η/2)/L^2:=by dsimp [ρ];ring
  rw [hr] at hh
  exact hh
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramPhysicalContourFourier432
