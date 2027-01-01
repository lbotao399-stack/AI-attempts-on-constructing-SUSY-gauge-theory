import ActualOldRawMeanColorQuadratic432

/-! SAME actual raw rooted frame, all genuine ordered pair paths.
The quantitative flat rooted first jet is its actual signed
path average, including negative stored predecessor reads.
No derivative of a chosen Borel selector. Source-only. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open Step17Source.Occupied.Marked
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
  ActualNativeQuaternionChord851 ActualPredictorTrueMean851
  ActualFrameRowMinimizer851 ActualNativeSignedRootedPredictor851
  ActualRepairPathCompatibility851
open ActualNativeGroupedPathPrice851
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

local notation "w" => actualOldUniformReference432 Order

def actualOldRawFrameSineResponse432(U:Config n) (y:Site m) (c:Fin 3) (i:Patch):ℝ:=
  frameResponse (G.site y) (G.pairPath y) w (fun e=>curvature (U e) c) i

theorem actualOldRawFrameLinearResidual432(U:Config n) (a:Site m→TagA) (y:Site m)
    (hpass:rawSiteOK432 G U y) (rev:Order≃Order)
    (hrev:∀i j o,rawPair432 G U y j i (rev o)=(rawPair432 G U y i j o)⁻¹)
    (hself:∀i o,rawPair432 G U y i i o=1)
    (K:ℕ) (δ:ℝ) (hδ:0≤δ) (hsmall:13*(K:ℝ)*δ<1)
    (hLen:∀i j o,(G.pairPath y i j o).length≤K)
    (hRead:∀i j o,∀e∈actualRouteReads (G.site y i) (G.pairPath y i j o),chord (U e)≤δ)
    (c:Fin 3) (i:Patch):
    |curvature (rawSelectedFrame432 G U a y i) c-
      ((Fintype.card Patch:ℝ)⁻¹*∑j:Patch,curvature (rawRootedMin432 G U y j) c)-
      actualOldRawFrameSineResponse432 G U y c i|≤
      98*((K:ℝ)*δ)^2:=by
  classical
  let ε:ℝ:=(K:ℝ)*δ
  have hε:0≤ε:=by positivity
  have hs13:13*ε<1:=by simpa [ε,mul_assoc] using hsmall
  have hweak:∀i j o,chord (rawPair432 G U y i j o)≤ε:=by
    intro i j o
    unfold rawPair432
    exact (actualOldLocalWeakRouteChord432 U (G.site y i) (G.pairPath y i j o) δ hδ
      (hRead i j o)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLen i j o) hδ)
  have hf:=actualOldRawRootedWeakFrame432 G U a y hpass rev hrev hself ε hε
    (by linarith) hweak
  have hr:=actualOldRawWeakFrameRowQuadratic432 G U a y hpass rev hrev hself ε hε hs13 hweak i
  let R:=rowTarget (rawPair432 G U y) (rawRootedMin432 G U y) i
  let ω:=rowWeight (I:=Patch) w
  have hω:∀s:Patch×Order,0≤ω s:=by intro s;unfold ω rowWeight actualOldUniformReference432;positivity
  have hs:∑o:Order,w o=1:=by
    unfold actualOldUniformReference432
    simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_ne_zero]
  have hωs:=rowWeightSum (I:=Patch) w hs
  have hmean:=actualOldMeanSineColorStrike432 R ω (rawSelectedFrame432 G U a y i)
    ((13*ε)^2/2) hr c
  have hlocal:∀s:Patch×Order,
      |curvature (R s) c-(curvature (rawRootedMin432 G U y s.1) c-
         sumSigned (fun e=>curvature (U e) c) (G.site y i) (G.pairPath y i s.1 s.2))|≤
        13*ε^2:=by
    intro s
    have hp:=actualOldSineProductQuadratic432 (rawRootedMin432 G U y s.1)
      (rawPair432 G U y i s.1 s.2)⁻¹ c
    rw [actualOldSineInverse432,chordInv] at hp
    have hfj:=hf s.1
    rw [rawSelectedFrame432,if_pos hpass] at hfj
    have hp':|curvature (R s) c-curvature (rawRootedMin432 G U y s.1) c+
      curvature (rawPair432 G U y i s.1 s.2) c|≤12*ε^2:=by
      unfold R rowTarget
      rw [←sub_neg_eq_add] 
      exact hp.trans (by nlinarith [mul_le_mul hfj (hweak i s.1 s.2) (Real.sqrt_nonneg _) (by positivity : 0≤12*ε)])
    have hsigned:=actualOldSineSignedPathQuadratic432 U (G.site y i) (G.pairPath y i s.1 s.2)
      c δ hδ (hRead i s.1 s.2)
    have hlen:((G.pairPath y i s.1 s.2).length:ℝ)*δ≤ε:=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hLen i s.1 s.2) hδ
    have hpath:|curvature (rawPair432 G U y i s.1 s.2) c-
      sumSigned (fun e=>curvature (U e) c) (G.site y i) (G.pairPath y i s.1 s.2)|≤ε^2/2:=by
      unfold rawPair432
      exact hsigned.trans (by nlinarith [mul_self_le_mul_self (by positivity : 0≤((G.pairPath y i s.1 s.2).length:ℝ)*δ) hlen])
    have he:curvature (R s) c-(curvature (rawRootedMin432 G U y s.1) c-
        sumSigned (fun e=>curvature (U e) c) (G.site y i) (G.pairPath y i s.1 s.2))=
      (curvature (R s) c-curvature (rawRootedMin432 G U y s.1) c+curvature (rawPair432 G U y i s.1 s.2) c)-
      (curvature (rawPair432 G U y i s.1 s.2) c-
        sumSigned (fun e=>curvature (U e) c) (G.site y i) (G.pairPath y i s.1 s.2)):=by ring
    rw [he]
    exact (abs_sub _ _).trans (by nlinarith)
  let b:=fun s:Patch×Order=>curvature (rawRootedMin432 G U y s.1) c-
    sumSigned (fun e=>curvature (U e) c) (G.site y i) (G.pairPath y i s.1 s.2)
  have hb:|(∑s,ω s*curvature (R s) c)-(∑s,ω s*b s)|≤13*ε^2:=by
    rw [←Finset.sum_sub_distrib]
    calc
      _≤∑s,|ω s*curvature (R s) c-ω s*b s|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑s,ω s*(13*ε^2):=by
        apply Finset.sum_le_sum
        intro s _
        rw [←mul_sub,abs_mul,abs_of_nonneg (hω s)]
        exact mul_le_mul_of_nonneg_left (hlocal s) (hω s)
      _=13*ε^2:=by rw [←Finset.sum_mul,hωs,one_mul]
  have hsum:(∑s,ω s*b s)=
      (Fintype.card Patch:ℝ)⁻¹*∑j:Patch,curvature (rawRootedMin432 G U y j) c+
        actualOldRawFrameSineResponse432 G U y c i:=by
    unfold b ω rowWeight actualOldRawFrameSineResponse432 frameResponse
    rw [Fintype.sum_prod_type]
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,hs,mul_one]
    simp_rw [mul_assoc,←Finset.mul_sum]
    ring
  rw [hsum] at hb
  have he:curvature (rawSelectedFrame432 G U a y i) c-
    ((Fintype.card Patch:ℝ)⁻¹*∑j:Patch,curvature (rawRootedMin432 G U y j) c)-
      actualOldRawFrameSineResponse432 G U y c i=
    (curvature (rawSelectedFrame432 G U a y i) c-∑s,ω s*curvature (R s) c)+
    ((∑s,ω s*curvature (R s) c)-
     ((Fintype.card Patch:ℝ)⁻¹*∑j:Patch,curvature (rawRootedMin432 G U y j) c+
      actualOldRawFrameSineResponse432 G U y c i)):=by ring
  rw [he]
  exact (abs_add_le _ _).trans (by nlinarith [hmean,hb])

/-- Root-normalization eliminates the actual original common mean. -/
theorem actualOldRawFrameRootedSineJet432(U:Config n) (a:Site m→TagA) (y:Site m)
    (hpass:rawSiteOK432 G U y) (rev:Order≃Order)
    (hrev:∀i j o,rawPair432 G U y j i (rev o)=(rawPair432 G U y i j o)⁻¹)
    (hself:∀i o,rawPair432 G U y i i o=1)
    (K:ℕ) (δ:ℝ) (hδ:0≤δ) (hsmall:13*(K:ℝ)*δ<1)
    (hLen:∀i j o,(G.pairPath y i j o).length≤K)
    (hRead:∀i j o,∀e∈actualRouteReads (G.site y i) (G.pairPath y i j o),chord (U e)≤δ)
    (c:Fin 3) (i:Patch):
    |curvature (rawSelectedFrame432 G U a y i) c-
      (actualOldRawFrameSineResponse432 G U y c i-actualOldRawFrameSineResponse432 G U y c (G.root y))|≤
      196*((K:ℝ)*δ)^2:=by
  let B:ℝ:=(Fintype.card Patch:ℝ)⁻¹*∑j:Patch,curvature (rawRootedMin432 G U y j) c
  have hi:=actualOldRawFrameLinearResidual432 G U a y hpass rev hrev hself K δ hδ hsmall hLen hRead c i
  have hj:=actualOldRawFrameLinearResidual432 G U a y hpass rev hrev hself K δ hδ hsmall hLen hRead c (G.root y)
  change |curvature (rawSelectedFrame432 G U a y i) c-B-actualOldRawFrameSineResponse432 G U y c i|≤_ at hi
  change |curvature (rawSelectedFrame432 G U a y (G.root y)) c-B-actualOldRawFrameSineResponse432 G U y c (G.root y)|≤_ at hj
  rw [rawSelectedFrameRoot432 G U a y] at hj
  have hzero:curvature (1:SU2) c=0:=by rw [curvature,XuGap.ActualU1AdjointAlgebraU01.fund_one,actualOldColorCoeffOne432]
  rw [hzero] at hj
  have he:curvature (rawSelectedFrame432 G U a y i) c-
      (actualOldRawFrameSineResponse432 G U y c i-actualOldRawFrameSineResponse432 G U y c (G.root y))=
      (curvature (rawSelectedFrame432 G U a y i) c-B-actualOldRawFrameSineResponse432 G U y c i)-
        (0-B-actualOldRawFrameSineResponse432 G U y c (G.root y)):=by ring
  rw [he]
  exact (abs_sub _ _).trans (by nlinarith [hi,hj])

end
end XuGap.ActualOldReverseRawTaggedPredictor432

