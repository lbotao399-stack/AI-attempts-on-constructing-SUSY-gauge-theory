import ActualOldNativeRawTaggedPredictorCore432
import ActualOldQuadraticNormalizedGroupMean432
import OriginalActualFrameSupCluster851

/-! Exact selected original raw frame row and actual successful
bond mean with quadratic radial normalization strike. Pair
reverse/self and actual measured local weak reads are explicit.
Source-only. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
  ActualPredictorTrueMean851 ActualFrameRowMinimizer851
  ActualNativeSignedRootedPredictor851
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

theorem actualOldRawSelectedFrameMean432(U:Config n) (a:Site m→TagA) (y:Site m)
    (hpass:rawSiteOK432 G U y) (rev:Order≃Order)
    (hrev:∀i j o,rawPair432 G U y j i (rev o)=(rawPair432 G U y i j o)⁻¹)
    (hself:∀i o,rawPair432 G U y i i o=1) (i:Patch)
    (hn:rowMean (rawPair432 G U y) (actualOldUniformReference432 Order)
      (rawRootedMin432 G U y) i≠0):
    rawSelectedFrame432 G U a y i=normalizedGroup
      (rowMean (rawPair432 G U y) (actualOldUniformReference432 Order)
        (rawRootedMin432 G U y) i) hn:=by
  classical
  let w:=actualOldUniformReference432 Order
  let R:=rowTarget (rawPair432 G U y) (rawRootedMin432 G U y) i
  let ω:=rowWeight (I:=Patch) w
  have hw:∀o,0≤w o:=by intro o;unfold w actualOldUniformReference432;positivity
  have hs:∑o,w o=1:=by
    unfold w actualOldUniformReference432
    simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_ne_zero]
  have hwrev:∀o,w (rev o)=w o:=by intro o;rfl
  let q:=normalizedGroup (actualAvg R ω) hn
  have hmin:=actualGlobalMinRow (rawPair432 G U y) w rev hrev hwrev hself hw
    (rawRootedMin432 G U y) (rawRootedMinCost432 G U y) i q
  have hobj:actualObjective R ω (rawRootedMin432 G U y i)≤actualObjective R ω q:=by
    dsimp [R,ω]
    rw [rowObjectiveRead,rowObjectiveRead]
    exact mul_le_mul_of_nonneg_left hmin (by positivity)
  have hu:=actualUniqueMean R ω (rowWeightSum w hs) hn (rawRootedMin432 G U y i)
  have he:rawRootedMin432 G U y i=q:=hu.2 (le_antisymm hobj hu.1)
  simpa [rawSelectedFrame432,hpass,q,R,ω,w,rowMean] using he

theorem actualOldRawSelectedBondMeanQuadratic432(U:Config n) (a:Site m→TagA)
    (b:Link m→TagB) (hδ:G.δQ≤1) (e:Link m) (hpass:rawBondOK432 G U a e)
    (ε:ℝ) (hε:0≤ε) (hweak:∀j,chord (rawConnector432 G U a e j)≤ε):
    ‖qvec (rawSelectedBond432 G U a b hδ e)-rawBondAverage432 G U a e‖≤ε^2/2:=by
  classical
  simp only [rawSelectedBond432,dif_pos hpass,rawBondAverage432]
  exact actualOldNormalizedMeanSupQuadratic432 (rawConnector432 G U a e)
    (rawBondWeight432 G e) (rawBondWeightNonneg432 G e) (rawBondWeightUnit432 G e)
    (rawBondOKNonzero432 G U a e hδ hpass) ε hε hweak

end
end XuGap.ActualOldReverseRawTaggedPredictor432

