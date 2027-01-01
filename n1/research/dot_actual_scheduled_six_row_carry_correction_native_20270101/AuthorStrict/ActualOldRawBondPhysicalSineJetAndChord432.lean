import ActualOldRawBondPhysicalSineJet432

/-! Literal actual raw bond normalized full J-pushforward mean.
On the true local weak complete path bank its first strike is
the existing rootedBond (exact same ordered paths and weight),
with an explicit quadratic error. No derivative of the selector.
Source-only. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open Step17Source.Occupied.Marked
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
  ActualNativeQuaternionChord851 ActualPredictorTrueMean851
  ActualFrameRowMinimizer851 ActualNativeSignedRootedPredictor851
  ActualRepairPathCompatibility851
open ActualNativeGroupedPathPrice851 ActualNativeSignedPathStokes948
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Nonempty Patch][DecidableEq Patch][Fintype Order][Nonempty Order]
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

theorem actualOldRawBondPhysicalSineJetAndChord432(U:Config n) (a:Site m→TagA) (b:Link m→TagB)
    (hδQ:G.δQ≤1) (e:Link m) (rev:Order≃Order)
    (K:ℕ) (δ:ℝ) (hδ:0≤δ) (hsmall:25*(K:ℝ)*δ<1)
    (hpassF:3*(K:ℝ)*δ<G.δF) (hpassQ:(25*(K:ℝ)*δ)^2/2<G.δQ)
    (hL:G.L≤K)
    (hrev:∀ y∈({e.1,advance e.1 e.2}:Finset (Site m)),∀i j o,
      rawPair432 G U y j i (rev o)=(rawPair432 G U y i j o)⁻¹)
    (hself:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),∀i o,rawPair432 G U y i i o=1)
    (hPLen:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),∀i j o,(G.pairPath y i j o).length≤K)
    (hRLen:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),∀i o,(G.rootPath y i o).length≤K)
    (hPRead:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),∀i j o,∀f∈actualRouteReads
      (G.site y i) (G.pairPath y i j o),chord (U f)≤δ)
    (hRRead:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),∀i o,∀f∈actualRouteReads
      (G.site y (G.root y)) (G.rootPath y i o),chord (U f)≤δ)
    (hSRead:∀j:TagB,∀f∈actualRouteReads (G.site e.1 (G.sampleLeft e j))
      (List.replicate G.L (.inl e.2)),chord (U f)≤δ)
    (c:Fin 3):
    |curvature (rawPredictor432 G U a b hδQ e) c-
      actualOldRawRootedBondSineResponse432 G U e c|≤875*((K:ℝ)*δ)^2 ∧
      chord (rawPredictor432 G U a b hδQ e)≤ 38*(K:ℝ)*δ:=by
  classical
  let ε:ℝ:=(K:ℝ)*δ
  have hε:0≤ε:=by positivity
  have h13:13*(K:ℝ)*δ<1:=by nlinarith
  have hpair:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),∀i j o,
      chord (rawPair432 G U y i j o)≤ε:=by
    intro y hy i j o
    unfold rawPair432
    exact (actualOldLocalWeakRouteChord432 U (G.site y i) (G.pairPath y i j o) δ hδ
      (hPRead y hy i j o)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hPLen y hy i j o) hδ)
  have hroot:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),∀i o,
      chord (rawRoot432 G U y i o)≤ε:=by
    intro y hy i o
    unfold rawRoot432
    exact (actualOldLocalWeakRouteChord432 U (G.site y (G.root y)) (G.rootPath y i o) δ hδ
      (hRRead y hy i o)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hRLen y hy i o) hδ)
  have hpass:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),rawSiteOK432 G U y:=by
    intro y hy
    exact actualOldRawSitePassWeakPaths432 G U y ε (by simpa [ε,mul_assoc] using hpassF)
      (hpair y hy) (hroot y hy)
  have hf:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),∀i,
      chord (rawSelectedFrame432 G U a y i)≤12*ε:=by
    intro y hy
    exact actualOldRawRootedWeakFrame432 G U a y (hpass y hy) rev (hrev y hy) (hself y hy)
      ε hε (by dsimp [ε];nlinarith) (hpair y hy)
  have hjet:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),∀i,
      |curvature (rawSelectedFrame432 G U a y i) c-
      (actualOldRawFrameSineResponse432 G U y c i-actualOldRawFrameSineResponse432 G U y c (G.root y))|≤196*ε^2:=by
    intro y hy i
    exact actualOldRawFrameRootedSineJet432 G U a y (hpass y hy) rev (hrev y hy) (hself y hy)
      K δ hδ h13 (hPLen y hy) (hPRead y hy) c i
  let left:=fun j:TagB=>rawSelectedFrame432 G U a e.1 (G.sampleLeft e j)
  let right:=fun j:TagB=>rawSelectedFrame432 G U a (advance e.1 e.2) (G.sampleRight e j)
  let path:=fun j:TagB=>signedTransport U (G.site e.1 (G.sampleLeft e j)) (List.replicate G.L (.inl e.2))
  have hleft:∀j,chord (left j)≤12*ε:=fun j=>hf _ (by simp) _
  have hright:∀j,chord (right j)≤12*ε:=fun j=>hf _ (by simp) _
  have hpath:∀j,chord (path j)≤ε:=by
    intro j
    exact (actualOldLocalWeakRouteChord432 U (G.site e.1 (G.sampleLeft e j))
      (List.replicate G.L (.inl e.2)) δ hδ (hSRead j)).trans
        (mul_le_mul_of_nonneg_right (by simpa using (show (G.L:ℝ)≤K by exact_mod_cast hL)) hδ)
  have hconn:∀j,chord (rawConnector432 G U a e j)≤25*ε:=by
    intro j
    change chord (left j*path j*(right j)⁻¹)≤_
    have h1:=nativeChordMul (left j) (path j)
    have h2:=nativeChordMul (left j*path j) (right j)⁻¹
    rw [chordInv] at h2
    linarith [hleft j,hright j,hpath j]
  have hsuccess:rawBondOK432 G U a e:=by
    apply (rawBondOKActualCost432 G U a e hδQ).2
    refine ⟨1,?_⟩
    have hh:(actualObjective (rawConnector432 G U a e) (rawBondWeight432 G e) 1)/2≤(25*ε)^2/2:=by
      unfold actualObjective
      simp only [one_mul,chordInv]
      apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).2
      calc
        _≤∑j,rawBondWeight432 G e j*(25*ε)^2:=Finset.sum_le_sum (fun j _=>
          mul_le_mul_of_nonneg_left (by exact pow_le_pow_left₀ (show 0≤chord (rawConnector432 G U a e j) by unfold chord; positivity) (hconn j) 2)
            (rawBondWeightNonneg432 G e j))
        _=(25*ε)^2:=by rw [←Finset.sum_mul,rawBondWeightUnit432 G e,one_mul]
    exact hh.trans_lt (by simpa [ε,mul_assoc] using hpassQ)
  have hrad:=actualOldRawSelectedBondMeanQuadratic432 G U a b hδQ e hsuccess (25*ε) (by positivity) hconn
  have hmean:=actualOldMeanSineColorStrike432 (rawConnector432 G U a e) (rawBondWeight432 G e)
    (rawSelectedBond432 G U a b hδQ e) ((25*ε)^2/2) hrad c
  let t:=fun j:TagB=>
    (actualOldRawFrameSineResponse432 G U e.1 c (G.sampleLeft e j)-
     actualOldRawFrameSineResponse432 G U e.1 c (G.root e.1))+
    sumSigned (fun f=>curvature (U f) c) (G.site e.1 (G.sampleLeft e j)) (List.replicate G.L (.inl e.2))-
    (actualOldRawFrameSineResponse432 G U (advance e.1 e.2) c (G.sampleRight e j)-
     actualOldRawFrameSineResponse432 G U (advance e.1 e.2) c (G.root (advance e.1 e.2)))
  have hterm:∀j,|curvature (rawConnector432 G U a e j) c-t j|≤562*ε^2:=by
    intro j
    have h1:=actualOldSineProductQuadratic432 (left j) (path j) c
    have h1':|curvature (left j*path j) c-curvature (left j) c-curvature (path j) c|≤12*ε^2:=
      h1.trans (by nlinarith [mul_le_mul (hleft j) (hpath j) (Real.sqrt_nonneg _) (by positivity : 0≤12*ε)])
    have hch:=nativeChordMul (left j) (path j)
    have h2:=actualOldSineProductQuadratic432 (left j*path j) (right j)⁻¹ c
    rw [actualOldSineInverse432,chordInv] at h2
    have h2':|curvature (left j*path j*(right j)⁻¹) c-curvature (left j*path j) c+curvature (right j) c|≤156*ε^2:=
      (by simpa [sub_neg_eq_add] using h2.trans (show chord (left j*path j)*chord (right j)≤156*ε^2 from by
        nlinarith [mul_le_mul (show chord (left j*path j)≤13*ε by linarith [hch,hleft j,hpath j])
          (hright j) (Real.sqrt_nonneg _) (by positivity : 0≤13*ε)]))
    have hP:=actualOldSineSignedPathQuadratic432 U (G.site e.1 (G.sampleLeft e j))
      (List.replicate G.L (.inl e.2)) c δ hδ (hSRead j)
    have hp':|curvature (path j) c-sumSigned (fun f=>curvature (U f) c) (G.site e.1 (G.sampleLeft e j))
      (List.replicate G.L (.inl e.2))|≤ε^2/2:=by
      refine hP.trans ?_
      simp only [List.length_replicate]
      have hh:(G.L:ℝ)*δ≤ε:=mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hδ
      nlinarith [mul_self_le_mul_self (by positivity : 0≤(G.L:ℝ)*δ) hh]
    have hl:=hjet e.1 (by simp) (G.sampleLeft e j)
    have hr:=hjet (advance e.1 e.2) (by simp) (G.sampleRight e j)
    change |curvature (left j*path j*(right j)⁻¹) c-t j|≤_
    unfold t
    -- triangle inequality with the five actual strikes (two products, two frames, one line)
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h1').1,(abs_le.mp h1').2,(abs_le.mp h2').1,(abs_le.mp h2').2,
      (abs_le.mp hp').1,(abs_le.mp hp').2,(abs_le.mp hl).1,(abs_le.mp hl).2,(abs_le.mp hr).1,(abs_le.mp hr).2]
  have hsum:|(∑j,rawBondWeight432 G e j*curvature (rawConnector432 G U a e j) c)-
    (∑j,rawBondWeight432 G e j*t j)|≤562*ε^2:=by
    rw [←Finset.sum_sub_distrib]
    calc
      _≤∑j,|rawBondWeight432 G e j*curvature (rawConnector432 G U a e j) c-rawBondWeight432 G e j*t j|:=
        Finset.abs_sum_le_sum_abs _ _
      _≤∑j,rawBondWeight432 G e j*(562*ε^2):=by
        apply Finset.sum_le_sum
        intro j _
        rw [←mul_sub,abs_mul,abs_of_nonneg (rawBondWeightNonneg432 G e j)]
        exact mul_le_mul_of_nonneg_left (hterm j) (rawBondWeightNonneg432 G e j)
      _=562*ε^2:=by rw [←Finset.sum_mul,rawBondWeightUnit432 G e,one_mul]
  have hread:(∑j,rawBondWeight432 G e j*t j)=actualOldRawRootedBondSineResponse432 G U e c:=rfl
  rw [hread] at hsum
  constructor
  · unfold rawPredictor432
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hmean).1,(abs_le.mp hmean).2,(abs_le.mp hsum).1,(abs_le.mp hsum).2]
  · have hAvg:‖rawBondAverage432 G U a e-qvec (1:SU2)‖≤25*ε:=by
      unfold rawBondAverage432 actualAvg
      have heq:(∑j:TagB,rawBondWeight432 G e j • qvec (rawConnector432 G U a e j))-qvec (1:SU2)=
          ∑j:TagB,rawBondWeight432 G e j • (qvec (rawConnector432 G U a e j)-qvec (1:SU2)):=by
        simp [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,rawBondWeightUnit432 G e]
      rw [heq]
      calc
        _≤∑j:TagB,‖rawBondWeight432 G e j •
          (qvec (rawConnector432 G U a e j)-qvec (1:SU2))‖:=norm_sum_le _ _
        _≤∑j:TagB,rawBondWeight432 G e j*(25*ε):=by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (rawBondWeightNonneg432 G e j),chordEuclidean]
          exact mul_le_mul_of_nonneg_left (hconn j) (rawBondWeightNonneg432 G e j)
        _=25*ε:=by rw [←Finset.sum_mul,rawBondWeightUnit432 G e,one_mul]
    unfold rawPredictor432
    rw [←chordEuclidean]
    have h:=norm_add_le (qvec (rawSelectedBond432 G U a b hδQ e)-rawBondAverage432 G U a e)
      (rawBondAverage432 G U a e-qvec (1:SU2))
    rw [sub_add_sub_cancel] at h
    have hεsmall:25*ε<1:=by simpa [ε,mul_assoc] using hsmall
    nlinarith [hrad,hAvg,mul_le_mul_of_nonneg_right hεsmall.le (show 0≤25*ε by positivity)]

end
end XuGap.ActualOldReverseRawTaggedPredictor432

