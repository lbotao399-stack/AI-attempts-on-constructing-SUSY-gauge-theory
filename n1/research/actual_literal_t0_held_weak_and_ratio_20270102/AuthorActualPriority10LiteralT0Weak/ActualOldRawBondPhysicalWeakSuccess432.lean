import ActualOldRawBondPhysicalSineJetAndChord432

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

theorem actualOldRawBondPhysicalWeakSuccess432(U:Config n) (a:Site m→TagA)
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
    :rawSiteOK432 G U e.1 ∧ rawSiteOK432 G U (advance e.1 e.2) ∧ rawBondOK432 G U a e:=by
  classical
  let ε:ℝ:=(K:ℝ)*δ
  have hε:0≤ε:=by positivity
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
  exact ⟨hpass e.1 (by simp),hpass (advance e.1 e.2) (by simp),hsuccess⟩
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldRawBondPhysicalWeakSuccess432
