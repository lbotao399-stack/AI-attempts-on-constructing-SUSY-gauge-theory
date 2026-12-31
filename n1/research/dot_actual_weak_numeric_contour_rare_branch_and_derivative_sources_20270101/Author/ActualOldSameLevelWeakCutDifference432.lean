import ActualOldWeakRetainedPathCoefficient432
import ActualOldRegisteredSameLevelAbsoluteSums432
import ActualOldUncutPhysicalNativeDFT432

/-! Exact actual same-level finite cut minus full uncut-flat
coefficient, retaining every omitted integer lift. Short path weak
comparison is local; every remaining path is charged its full
actual coefficient twice (cut physical transport and flat). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851
noncomputable section
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem actualOldBoundedLiftSurjOnCube432(R:ℕ)(z:LiftVector)
    (h:∀i,(z i).natAbs≤R):∃u:Fin 4→Fin (2*R+1),boundedLiftVector R u=z:=by
  let u:Fin 4→Fin (2*R+1):=fun i=>⟨(z i+(R:ℤ)).toNat,by
    have hi:=h i
    omega⟩
  refine ⟨u,?_⟩
  funext i
  unfold boundedLiftVector u
  have hi:=h i
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem actualOldCanonicalCutFullLift432{A D:Type}(sym:FlatSymbol A D)(U:Config n)
    (R:ℕ)(x y:Site n)(a:A)(b:D)(ca cb:Fin 3):
    actualCanonicalGaugeCoefficient sym U R x y a b ca cb=
      ∑'z:LiftVector,if (canonicalRoute z).length≤R∧endSigned x (canonicalRoute z)=y then
        actualPhysicalFourierCoefficient sym z a b*gaugeTransportEntry U x (canonicalRoute z) ca cb else 0:=by
  classical
  let bank:Finset LiftVector:=Finset.univ.image (boundedLiftVector R)
  have hs:∀z∉bank,¬(canonicalRoute z).length≤R:=by
    intro z hz h
    rw [canonicalRoute_length] at h
    have hb:∀i,(z i).natAbs≤R:=fun i=>
      (Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)).trans h
    obtain ⟨u,hu⟩:=actualOldBoundedLiftSurjOnCube432 R z hb
    exact hz (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩)
  rw [tsum_eq_sum (s:=bank) (fun z hz=>by simp [hs z hz])]
  unfold actualCanonicalGaugeCoefficient bank
  rw [Finset.sum_image (fun u _ v _ h=>boundedLiftVector_injective R h)]
  rfl

def actualOldSameLevelDiffWeight432{A D:Type}(sym:FlatSymbol A D)
    (a:A)(b:D)(r:ℕ)(δ:ℝ)(z:LiftVector):ℝ:=
  |actualPhysicalFourierCoefficient sym z a b|*
    (if (canonicalRoute z).length≤r then 2*(canonicalRoute z).length*δ else 2)

theorem actualOldSameLevelDiffWeightNonneg432{A D:Type}(sym:FlatSymbol A D)
    (a:A)(b:D)(r:ℕ)(δ:ℝ)(hδ:0≤δ)(z:LiftVector):
    0≤actualOldSameLevelDiffWeight432 sym a b r δ z:=by
  unfold actualOldSameLevelDiffWeight432
  split <;> positivity

theorem actualOldCanonicalWeakCutDiffEntry432{A D:Type}(sym:FlatSymbol A D)(U:Config n)
    (R r:ℕ)(hr:r≤R)(x y:Site n)(a:A)(b:D)(ca cb:Fin 3)(δ:ℝ)(hδ:0≤δ)
    (hWeak:∀z:LiftVector,(canonicalRoute z).length≤r→endSigned x (canonicalRoute z)=y→
      ∀e∈actualRouteReads x (canonicalRoute z),chord (U e)≤δ)
    (hAbs:Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient sym z a b|))
    (hW:Summable (actualOldSameLevelDiffWeight432 sym a b r δ)):
    |actualCanonicalGaugeCoefficient sym U R x y a b ca cb-
      actualOldUncutFlatCanonical432 sym x y a b ca cb|≤
      ∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then
        actualOldSameLevelDiffWeight432 sym a b r δ z else 0:=by
  classical
  rw [actualOldCanonicalCutFullLift432]
  unfold actualOldUncutFlatCanonical432
  let f:=fun z:LiftVector=>if (canonicalRoute z).length≤R∧endSigned x (canonicalRoute z)=y then
    actualPhysicalFourierCoefficient sym z a b*gaugeTransportEntry U x (canonicalRoute z) ca cb else 0
  let g:=fun z:LiftVector=>if endSigned x (canonicalRoute z)=y then
    actualPhysicalFourierCoefficient sym z a b*(if ca=cb then 1 else 0) else 0
  have hf:Summable f:=by
    apply Summable.of_norm_bounded hAbs
    intro z
    by_cases hz:(canonicalRoute z).length≤R∧endSigned x (canonicalRoute z)=y
    · simp [f,hz,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (actualOldGaugeTransportAbs432 _ _ _ _ _)
    · simp [f,hz,Real.norm_eq_abs]
  have hg:Summable g:=by
    apply Summable.of_norm_bounded hAbs
    intro z
    by_cases hz:endSigned x (canonicalRoute z)=y <;> by_cases hd:ca=cb <;>
      simp [g,hz,hd,Real.norm_eq_abs]
  change |(∑'z,f z)-(∑'z,g z)|≤_
  rw [←tsum_sub hf hg]
  have hw:Summable (fun z:LiftVector=>if endSigned x (canonicalRoute z)=y then
    actualOldSameLevelDiffWeight432 sym a b r δ z else 0):=by
    apply Summable.of_norm_bounded hW
    intro z
    by_cases hz:endSigned x (canonicalRoute z)=y <;>
      simp [hz,Real.norm_eq_abs,abs_of_nonneg (actualOldSameLevelDiffWeightNonneg432 sym a b r δ hδ z)]
  refine (norm_tsum_le_tsum_norm (hf.sub hg)).trans ?_
  apply tsum_le_tsum (fun z=>?_) (hf.sub hg).norm hw
  by_cases he:endSigned x (canonicalRoute z)=y
  · by_cases hs:(canonicalRoute z).length≤r
    · have hm:=actualOldLocalWeakAdjointEntry432 U x (canonicalRoute z) δ ca cb hδ (hWeak z hs he)
      simp [f,g,he,hs.trans hr,hs,actualOldSameLevelDiffWeight432,←mul_sub,abs_mul,Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg (actualPhysicalFourierCoefficient sym z a b))]
    · by_cases hR:(canonicalRoute z).length≤R
      · simp [f,g,he,hs,hR,actualOldSameLevelDiffWeight432,Real.norm_eq_abs,←mul_sub,abs_mul]
        have hu:=actualOldGaugeTransportAbs432 U x (canonicalRoute z) ca cb
        have hd: |gaugeTransportEntry U x (canonicalRoute z) ca cb-(if ca=cb then 1 else 0)|≤2:=by
          calc
            _≤|gaugeTransportEntry U x (canonicalRoute z) ca cb|+|(if ca=cb then 1 else 0):ℝ|:=abs_sub _ _
            _≤2:=by by_cases h:ca=cb <;> simp [h] <;> linarith
        exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      · simp [f,g,he,hs,hR,actualOldSameLevelDiffWeight432,Real.norm_eq_abs,abs_mul]
        by_cases hd:ca=cb <;> simp [hd] <;> positivity
  · simp [f,g,he]

end
end Step17Source.Occupied.Marked
