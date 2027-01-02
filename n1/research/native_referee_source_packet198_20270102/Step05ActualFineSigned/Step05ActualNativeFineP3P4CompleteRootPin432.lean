import Step05ActualNativeFineAllRowsRootPin432

/-! The actual original Wilson and ell degree-three/four root bank
uses the same full finite face/color rosters. Root and pinned
bounds are products of the true F/E derivative prices; the Wilson
degree-four color double sum occurs once per face. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N:ℕ+)
local instance fineCompleteN:NeZero N.val:=⟨N.ne_zero⟩
local instance fineCompleteMetric:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "R"=>Site N.val
local notation "r0"=>nativeCenteredParent (m:=N.val) 1
local notation "i0"=>rawTopNativeFineTensorAnchor432 (n:=N.val) (m:=N.val) 1

theorem rawTopNativeFineP3CompleteRootPin432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row):
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let C:=rawTopNativeFineRowRootPinConst432 J κmin row
    let ρ:=η/16
    rawTopNativeRootPinBound432 r0 i0 ρ (rawTopNativeFineP3RootTensor432 steps row)
      ((Fintype.card HistTwo:ℝ)*3*(|row.cdfine| *(C*C)+C*C)):=by
  intro η C ρ
  have h(k:ℕ)(hk:k≤3)(a:HistTwo)(c:Fin 3):=rawTopNativeFineAllRowsRootPin432 N J steps hA hJ κmin hmin hκ row hRow k hk a c
  have hTerm(a:HistTwo)(c:Fin 3):rawTopNativeRootPinBound432 r0 i0 ρ
    (fun x q=>row.cdfine*rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 1 a c) (rawTopNativeFineFRowTensor432 2 a c) x q+
      rawTopNativeTensorConcat432 (rawTopNativeFineERowTensor432 1 steps row a c) (rawTopNativeFineERowTensor432 2 steps row a c) x q)
      (|row.cdfine| *(C*C)+C*C):=by
    apply rawTopNativeRootPinAdd432
    · apply rawTopNativeRootPinScale432
      exact rawTopNativeRootPinConcat432 r0 i0 ρ _ _ C C (h 1 (by omega) a c).1 (h 2 (by omega) a c).1
    · exact rawTopNativeRootPinConcat432 r0 i0 ρ _ _ C C (h 1 (by omega) a c).2 (h 2 (by omega) a c).2
  unfold rawTopNativeFineP3RootTensor432
  have hAll:=rawTopNativeRootPinSum432 r0 i0 ρ _ (fun a:HistTwo=>∑c:Fin 3,(|row.cdfine| *(C*C)+C*C))
    (fun a=>rawTopNativeRootPinSum432 r0 i0 ρ _ (fun c:Fin 3=>|row.cdfine| *(C*C)+C*C) (hTerm a))
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,mul_assoc] using hAll

theorem rawTopNativeFineP4CompleteRootPin432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row):
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let C:=rawTopNativeFineRowRootPinConst432 J κmin row
    let ρ:=η/16
    let A:=C*C+(|(1/2:ℝ)|)*(C*C)
    rawTopNativeRootPinBound432 r0 i0 ρ (rawTopNativeFineP4RootTensor432 steps row)
      ((Fintype.card HistTwo:ℝ)*3*(|row.cdfine| *A+(C*C)+|(1/2:ℝ)| *(C*C))+
        |row.cdfine/8| *((Fintype.card HistTwo:ℝ)*3*3*((C*C)*(C*C)))):=by
  intro η C ρ A
  have h(k:ℕ)(hk:k≤3)(a:HistTwo)(c:Fin 3):=rawTopNativeFineAllRowsRootPin432 N J steps hA hJ κmin hmin hκ row hRow k hk a c
  let F:=fun k (a:HistTwo)(c:Fin 3)=>rawTopNativeFineFRowTensor432 (n:=N.val) k a c
  let E:=fun k (a:HistTwo)(c:Fin 3)=>rawTopNativeFineERowTensor432 (n:=N.val) k steps row a c
  let F13:=fun a c=>rawTopNativeTensorConcat432 (F 1 a c) (F 3 a c)
  let F22:=fun a c=>rawTopNativeTensorConcat432 (F 2 a c) (F 2 a c)
  let E13:=fun a c=>rawTopNativeTensorConcat432 (E 1 a c) (E 3 a c)
  let E22:=fun a c=>rawTopNativeTensorConcat432 (E 2 a c) (E 2 a c)
  have hF13(a:HistTwo)(c:Fin 3):rawTopNativeRootPinBound432 r0 i0 ρ (F13 a c) (C*C):=
    rawTopNativeRootPinConcat432 r0 i0 ρ _ _ C C (h 1 (by omega) a c).1 (h 3 (by omega) a c).1
  have hF22(a:HistTwo)(c:Fin 3):rawTopNativeRootPinBound432 r0 i0 ρ (F22 a c) (C*C):=
    rawTopNativeRootPinConcat432 r0 i0 ρ _ _ C C (h 2 (by omega) a c).1 (h 2 (by omega) a c).1
  have hE13(a:HistTwo)(c:Fin 3):rawTopNativeRootPinBound432 r0 i0 ρ (E13 a c) (C*C):=
    rawTopNativeRootPinConcat432 r0 i0 ρ _ _ C C (h 1 (by omega) a c).2 (h 3 (by omega) a c).2
  have hE22(a:HistTwo)(c:Fin 3):rawTopNativeRootPinBound432 r0 i0 ρ (E22 a c) (C*C):=
    rawTopNativeRootPinConcat432 r0 i0 ρ _ _ C C (h 2 (by omega) a c).2 (h 2 (by omega) a c).2
  have hTerm(a:HistTwo)(c:Fin 3):rawTopNativeRootPinBound432 r0 i0 ρ
      (fun x q=>row.cdfine*(F13 a c x q+(1/2:ℝ)*F22 a c x q)+E13 a c x q+(1/2:ℝ)*E22 a c x q)
      (|row.cdfine| *A+(C*C)+|(1/2:ℝ)| *(C*C)):=by
    apply rawTopNativeRootPinAdd432
    · apply rawTopNativeRootPinAdd432
      · apply rawTopNativeRootPinScale432
        exact rawTopNativeRootPinAdd432 r0 i0 ρ _ _ _ _ (hF13 a c)
          (rawTopNativeRootPinScale432 r0 i0 ρ _ (1/2) _ (hF22 a c))
      · exact hE13 a c
    · exact rawTopNativeRootPinScale432 r0 i0 ρ _ (1/2) _ (hE22 a c)
  let T11:=fun a c=>rawTopNativeTensorConcat432 (F 1 a c) (F 1 a c)
  have h11(a:HistTwo)(c:Fin 3):rawTopNativeRootPinBound432 r0 i0 ρ (T11 a c) (C*C):=
    rawTopNativeRootPinConcat432 r0 i0 ρ _ _ C C (h 1 (by omega) a c).1 (h 1 (by omega) a c).1
  have hW(a:HistTwo)(c d:Fin 3):rawTopNativeRootPinBound432 r0 i0 ρ
      (rawTopNativeTensorConcat432 (T11 a c) (T11 a d)) ((C*C)*(C*C)):=
    rawTopNativeRootPinConcat432 r0 i0 ρ _ _ (C*C) (C*C) (h11 a c) (h11 a d)
  let D:=|row.cdfine| *A+(C*C)+|(1/2:ℝ)| *(C*C)
  have hDirect:=rawTopNativeRootPinSum432 r0 i0 ρ _ (fun a:HistTwo=>∑c:Fin 3,D)
    (fun a=>rawTopNativeRootPinSum432 r0 i0 ρ _ (fun c:Fin 3=>D) (hTerm a))
  have hWilson:=rawTopNativeRootPinSum432 r0 i0 ρ _ (fun a:HistTwo=>∑c:Fin 3,∑d:Fin 3,(C*C)*(C*C))
    (fun a=>rawTopNativeRootPinSum432 r0 i0 ρ _ (fun c:Fin 3=>∑d:Fin 3,(C*C)*(C*C))
      (fun c=>rawTopNativeRootPinSum432 r0 i0 ρ _ (fun d:Fin 3=>(C*C)*(C*C)) (hW a c)))
  have hFinal:=rawTopNativeRootPinAdd432 r0 i0 ρ _ _ _ _ hDirect
    (rawTopNativeRootPinScale432 r0 i0 ρ _ (row.cdfine/8) _ hWilson)
  unfold rawTopNativeFineP4RootTensor432 rawTopNativeFineP4WilsonQuarticTensor432
  simpa only [rawTopNativeFineP4RootTensor432,rawTopNativeFineP4WilsonQuarticTensor432,F,E,F13,F22,E13,E22,T11,D,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,mul_assoc] using hFinal

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineP3CompleteRootPin432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineP4CompleteRootPin432
