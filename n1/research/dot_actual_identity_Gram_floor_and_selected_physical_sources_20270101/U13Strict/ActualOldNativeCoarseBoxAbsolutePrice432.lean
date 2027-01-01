import ActualOldNativeCoarseSourceCoefficients432
import ActualOldNativeCoarseBoxMass432
import ActualOldNativeAffectedOwnedPathPrice432

/-! Original (10.14) actual coarse part of mismatch. Exact
coarse direct/ellc coefficients composed with literal fine Box and
stored boundary; large input columns charged once inside same
physical component. Only remaining physical (10.5) Box chord
estimate and actual ellc row/column price supplied. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualInnerOwnerRefinement851
 XuGap.ActualChosenSeedSector851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualAffectedNativeCoarseSource851 XuGap.ActualAffectedOwnedPathPrice851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q cut
local notation "C"=>RegisteredFace M.val
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val

theorem actualOldNativeCoarseCoefSame432 (q:CC C)(z:C×Fin 3):
    actualOldNativeCoarseTransportCoef432 S step row v U Ubar W Q cut q z=coarseCoef X z q:=by
  classical
  unfold actualOldNativeCoarseTransportCoef432 coarseCoef
  by_cases h:q.2.1=0 <;> simp [h]

theorem actualOldNativeCoarseBoxAbsolutePrice432
    (Sf:Finset F)(Sn:Finset B){Flag:Type}[Fintype Flag][DecidableEq Flag]
    (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
    (A:ActualInnerComponent (generatedSeedSites X step.L flag Sf Sn Bad) r)
    (Aff:Finset C)(hAff:Aff⊆actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q cut flag Sf Sn Bad r A)
    (χ:ℝ→ℝ)(aF aN t T:ℝ)(R:ℕ)(k Er Ec:ℝ)
    (hr:0≤r)(hR:((cut/step.L:ℕ):ℝ)+R≤18*r)(hN:((cut/step.L:ℕ):ℝ)+1≤18*r)
    (haF:0<aF)(haN:0<aN)(ht:2*aF≤t)(hT:2*aN≤T)(hχ:∀z,4≤z→χ z=0)
    (h:actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q cut Sf Sn χ aF aN≠0)
    (hNM:N.val=step.L*M.val)(hm:1<M.val)(hk:0≤k)(hEr:0≤Er)(hEc:0≤Ec)
    (hRow:∀q:C,∀a:Fin 3,∑z:C×Fin 3,|(X).ellc (q,a) z|≤Er)
    (hCol:∀z:C×Fin 3,∑q:C×Fin 3,|(X).ellc q z|≤Ec)
    (hBox:∀z:C×Fin 3,chord ((X).coarseGroup z.1)≤
      (∑p∈actualOldNativeRegisteredFineBox432 step.L R z.1,k*chord ((X).fineGroup p))+
      ∑b∈actualOldNativeCoarseBoundarySet432 z.1,chord ((X).noiseGroup b)):
    let Af:=actualOldNativeInnerFineComponent432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    let An:=actualOldNativeInnerNoiseComponent432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    let Cr:=max (Real.sqrt (X).cdc) Er
    let Cc:=Real.sqrt (X).cdc+Ec
    ∑q∈Aff,∑i:Fin 2,∑a:Fin 3,|(X).eval.coarse (q,i,a)|≤
      (t*(Cr*(k*(6*(step.L:ℝ)^4*(2*(R:ℝ)+1)^4)))+T*(Cr*4))*(6*(Aff.card:ℝ))+
      (Cc*(18*k*(2*(R:ℝ)+1)^4))*(∑p∈Af.filter (fun p=>t<chord ((X).fineGroup p)),chord ((X).fineGroup p))+
      (Cc*1458)*(∑b∈An.filter (fun b=>T<chord ((X).noiseGroup b)),chord ((X).noiseGroup b)):=by
  classical
  intro Af An Cr Cc
  let A0:=Aff×ˢ(Finset.univ:Finset (Fin 2×Fin 3))
  let P:=coarseCoef X
  let LF:=actualOldNativeFineBoxCoef432 (N:=N) (M:=M) step.L R k
  let LN:=actualOldNativeNoiseBoxCoef432 (M:=M) -- actual coarse native boundary
  let f:=fun p:F=>chord ((X).fineGroup p)
  let n:=fun b:B=>chord ((X).noiseGroup b)
  let ef:=fun z:C×Fin 3=>∑p∈actualOldNativeRegisteredFineBox432 step.L R z.1,k*f p
  let en:=fun z:C×Fin 3=>∑b∈actualOldNativeCoarseBoundarySet432 z.1,n b
  have hf:∀p,0≤f p:=fun _=>Real.sqrt_nonneg _
  have hn:∀b,0≤n b:=fun _=>Real.sqrt_nonneg _
  have hef:∀z,0≤ef z:=fun z=>Finset.sum_nonneg (fun p _=>mul_nonneg hk (hf p))
  have hen:∀z,0≤en z:=fun z=>Finset.sum_nonneg (fun b _=>hn b)
  have hEF(z:C×Fin 3):|ef z|≤∑p:F,|LF p z| * f p:=by
    rw [abs_of_nonneg (hef _)]
    unfold ef LF actualOldNativeFineBoxCoef432
    simp only [apply_ite abs,abs_zero,abs_of_nonneg hk,ite_mul,zero_mul,←Finset.sum_filter]
    rw [show Finset.univ.filter (fun p:F=>p∈actualOldNativeRegisteredFineBox432 step.L R z.1)=
      actualOldNativeRegisteredFineBox432 step.L R z.1 by ext;simp]
  have hEN(z:C×Fin 3):|en z|≤∑b:B,|LN b z| * n b:=by
    rw [abs_of_nonneg (hen _)]
    unfold en LN actualOldNativeNoiseBoxCoef432
    simp only [apply_ite abs,abs_zero,abs_one,ite_mul,zero_mul,one_mul,←Finset.sum_filter]
    rw [show Finset.univ.filter (fun b:B=>b∈actualOldNativeCoarseBoundarySet432 z.1)=
      actualOldNativeCoarseBoundarySet432 z.1 by ext;simp]
  have hProw:∀q∈A0,∑z:C×Fin 3,|P z q|≤Cr:=
    fun q _=>coarseCoefRow X q Er hRow
  have hPcol:∀z:C×Fin 3,∑q∈A0,|P z q|≤Cc:=fun z=>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)).trans
      (coarseCoefColumn X z Ec hCol)
  have hown:=actualOldNativeCoarseBoxTransportOwners432 S step row v U Ubar W Q cut Sf Sn flag Bad r A
    χ aF aN t T R hr hR hN haF haN ht hT hχ h
  have hcloseF:∀q∈A0,∀p:F,p∉Af→t<f p→∀z:C×Fin 3,P z q=0∨ LF p z=0:=by
    intro q hq p hp hp' z
    by_cases hh:P z q=0
    · exact Or.inl hh
    · right
      have he:=actualOldNativeCoarseCoefSame432 S step row v U Ubar W Q cut q z
      have hcoef:actualOldNativeCoarseTransportCoef432 S step row v U Ubar W Q cut q z≠0:=by rwa [he]
      have hq0:q.1∈Aff:=(Finset.mem_product.mp hq).1
      have hown0:∀p∈actualOldNativeRegisteredFineBox432 step.L R z.1,t<f p→p∈Af:=
        (hown q.1 (hAff hq0) z q.2.1 q.2.2 hcoef).1
      have hn:p∉actualOldNativeRegisteredFineBox432 step.L R z.1:=fun hp0=>hp (hown0 p hp0 hp')
      simp [LF,actualOldNativeFineBoxCoef432,hn]
  have hcloseN:∀q∈A0,∀b:B,b∉An→T<n b→∀z:C×Fin 3,P z q=0∨LN b z=0:=by
    intro q hq b hb hb' z
    by_cases hh:P z q=0
    · exact Or.inl hh
    · right
      have he:=actualOldNativeCoarseCoefSame432 S step row v U Ubar W Q cut q z
      have hcoef:actualOldNativeCoarseTransportCoef432 S step row v U Ubar W Q cut q z≠0:=by rwa [he]
      have hq0:q.1∈Aff:=(Finset.mem_product.mp hq).1
      have hown0:∀b∈actualOldNativeCoarseBoundarySet432 z.1,T<n b→b∈An:=
        (hown q.1 (hAff hq0) z q.2.1 q.2.2 hcoef).2
      have hn0:b∉actualOldNativeCoarseBoundarySet432 z.1:=fun hb0=>hb (hown0 b hb0 hb')
      simp [LN,actualOldNativeNoiseBoxCoef432,hn0]
  have hCr:0≤Cr:= (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hCc:0≤Cc:=add_nonneg (Real.sqrt_nonneg _) hEc
  have ht0:0≤t:=by linarith
  have hT0:0≤T:=by linarith
  have hpriceF:=actualOwnedAffectedPrice P LF A0 Af ef f t Cr Cc
    (k*(6*(step.L:ℝ)^4*(2*(R:ℝ)+1)^4)) (18*k*(2*(R:ℝ)+1)^4)
    ht0 hCr hCc (by positivity) (by positivity) hf hEF hProw hPcol
    (actualOldNativeFineBoxCoefRow432 step.L R step.hL hNM k hk)
    (fun p _ _=>actualOldNativeFineBoxCoefColumn432 step.L R k hk p) hcloseF
  have hpriceN:=actualOwnedAffectedPrice P LN A0 An en n T Cr Cc 4 1458
    hT0 hCr hCc (by norm_num) (by norm_num) hn hEN hProw hPcol
    (actualOldNativeNoiseBoxCoefRow432 hm) (fun b _ _=>actualOldNativeNoiseBoxCoefColumn432 b) hcloseN
  have hvec:∑q∈A0,|(X).eval.coarse q|≤
      (∑q∈A0,∑z:C×Fin 3,|P z q| * |ef z|)+(∑q∈A0,∑z:C×Fin 3,|P z q| * |en z|):=by
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q _
    refine (actualCoarseSource X q).trans ?_
    apply Finset.sum_le_sum
    intro z _
    rw [←mul_add,abs_of_nonneg (hef z),abs_of_nonneg (hen z)]
    exact mul_le_mul_of_nonneg_left (hBox z) (abs_nonneg _)
  have hcard:(A0.card:ℝ)=6*(Aff.card:ℝ):=by simp [A0,Finset.card_product,Fintype.card_prod];ring
  rw [hcard] at hpriceF hpriceN
  have hfin:=hvec.trans (add_le_add hpriceF hpriceN)
  have hleft:(∑q∈A0,|(X).eval.coarse q|)=∑q∈Aff,∑i:Fin 2,∑a:Fin 3,|(X).eval.coarse (q,i,a)|:=by
    unfold A0
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q _
    rw [Fintype.sum_prod_type]
  rw [hleft] at hfin
  exact hfin.trans (le_of_eq (by ring))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseBoxAbsolutePrice432
