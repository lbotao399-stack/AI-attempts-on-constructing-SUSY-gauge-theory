import ActualOldRawSelectedMeanQuadratic432

/-! Actual raw protected branch weak frame and its quadratic
radial normalization strike. Rebind the existing ORIGINAL complete
pointwise cluster to this exact selected compact rooted minimizer;
does not require caller-supplied nearness of its choice. Source-only. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
  ActualPredictorTrueMean851 ActualFrameRowMinimizer851
  ActualNativeSignedRootedPredictor851 ActualRepairPathCompatibility851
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

theorem actualOldRawRootedWeakFrame432(U:Config n) (a:Site m→TagA) (y:Site m)
    (hpass:rawSiteOK432 G U y) (rev:Order≃Order)
    (hrev:∀i j o,rawPair432 G U y j i (rev o)=(rawPair432 G U y i j o)⁻¹)
    (hself:∀i o,rawPair432 G U y i i o=1)
    (ε:ℝ) (hε:0≤ε) (hsmall:3*ε<1)
    (hweak:∀i j o,chord (rawPair432 G U y i j o)≤ε):
    ∀i,chord (rawSelectedFrame432 G U a y i)≤12*ε:=by
  classical
  let w:=actualOldUniformReference432 Order
  have hw:∀o,0≤w o:=by intro o;unfold w actualOldUniformReference432;positivity
  have hs:∑o,w o=1:=by
    unfold w actualOldUniformReference432
    simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_ne_zero]
  have hwrev:∀o,w (rev o)=w o:=by intro o;rfl
  obtain ⟨x0,hx⟩:=actualRowPointwiseCluster (rawPair432 G U y) w hw hs rev hrev hwrev hself
    (rawRootedMin432 G U y) (rawRootedMinCost432 G U y) ε hε hsmall hweak
  have hroot:=hx (G.root y)
  rw [rawRootedMinRoot432 G U y,one_mul,chordInv] at hroot
  intro i
  rw [rawSelectedFrame432,if_pos hpass]
  have ht:=nativeChordMul (rawRootedMin432 G U y i*(rawRootedMin432 G U y x0)⁻¹)
    (rawRootedMin432 G U y x0)
  have he:(rawRootedMin432 G U y i*(rawRootedMin432 G U y x0)⁻¹)*
      rawRootedMin432 G U y x0=rawRootedMin432 G U y i:=by group
  rw [he] at ht
  linarith [hx i]

theorem actualOldRawWeakFrameRowQuadratic432(U:Config n) (a:Site m→TagA) (y:Site m)
    (hpass:rawSiteOK432 G U y) (rev:Order≃Order)
    (hrev:∀i j o,rawPair432 G U y j i (rev o)=(rawPair432 G U y i j o)⁻¹)
    (hself:∀i o,rawPair432 G U y i i o=1)
    (ε:ℝ) (hε:0≤ε) (hsmall:13*ε<1)
    (hweak:∀i j o,chord (rawPair432 G U y i j o)≤ε) (i:Patch):
    ‖qvec (rawSelectedFrame432 G U a y i)-
      rowMean (rawPair432 G U y) (actualOldUniformReference432 Order)
       (rawRootedMin432 G U y) i‖≤(13*ε)^2/2:=by
  classical
  let w:=actualOldUniformReference432 Order
  let R:=rowTarget (rawPair432 G U y) (rawRootedMin432 G U y) i
  let ω:=rowWeight (I:=Patch) w
  have hw:∀o,0≤w o:=by intro o;unfold w actualOldUniformReference432;positivity
  have hs:∑o,w o=1:=by
    unfold w actualOldUniformReference432
    simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_ne_zero]
  have hω:∀s,0≤ω s:=by intro s;unfold ω rowWeight;exact mul_nonneg (by positivity) (hw s.2)
  have hωs:=rowWeightSum (I:=Patch) w hs
  have hf:=actualOldRawRootedWeakFrame432 G U a y hpass rev hrev hself ε hε
    (by linarith) hweak
  have hR:∀s,chord (R s)≤13*ε:=by
    intro s
    have h:=nativeChordMul (rawRootedMin432 G U y s.1) (rawPair432 G U y i s.1 s.2)⁻¹
    rw [chordInv] at h
    have hh:=hf s.1
    rw [rawSelectedFrame432,if_pos hpass] at hh
    change chord (rawRootedMin432 G U y s.1*(rawPair432 G U y i s.1 s.2)⁻¹)≤_
    linarith [hweak i s.1 s.2]
  have hm:∑s,ω s*chord (R s)<1:=by
    calc
      _≤∑s,ω s*(13*ε):=Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (hR s) (hω s))
      _=13*ε:=by rw [←Finset.sum_mul,hωs,one_mul]
      _<1:=hsmall
  have hn:=actualAvgNonzero R ω hω hωs hm
  have he:=actualOldRawSelectedFrameMean432 G U a y hpass rev hrev hself i hn
  rw [he]
  exact actualOldNormalizedMeanSupQuadratic432 R ω hω hωs hn (13*ε) (by positivity) hR

end
end XuGap.ActualOldReverseRawTaggedPredictor432

