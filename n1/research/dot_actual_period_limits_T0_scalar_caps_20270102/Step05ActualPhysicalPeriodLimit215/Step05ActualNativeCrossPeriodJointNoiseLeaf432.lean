import Step05ActualNativeCrossPeriodOriginalPredictor432

/-! Exact same original physical single joint noise-bond Taylor leaf
on two periods with the actual local center/normalized predictor
branches and equal physical coarse strikes. The genuine selected
branch equalities are explicit input from the preceding local
read theorems; no fitted stationary or synthetic noise polynomial. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompactAngle851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators Topology
open Filter
variable {n m n' m':ℕ}[NeZero n][NeZero m][NeZero n'][NeZero m']
variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (H:RawPredictorGeometry (n:=n') (m:=m') (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

def rawTopNativeOriginalNoiseLeaf432(rad:ℝ)(a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1)
    (A:RawTopPhysicalPotential432 n)(χ:Site m→Fin 3→ℝ)(B:RawTopPhysicalPotential432 m)(e:Link m)(s:ℝ):ℝ:=
  2-traceReal (fundamental (rawTopOriginalPotentialGroup432 B s e*
    (rawTopOriginalJointBond432 G rad (rawTopOriginalPotentialGroup432 A s) a b hδ
      (rawTopOriginalFrameGroup432 χ s) e)⁻¹))

theorem rawTopNativeCrossPeriodJointNoiseLeaf432(rad:ℝ)(a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1)
    (a':Site m'→TagA)(b':Link m'→TagB)(hδ':H.δQ≤1)
    (A:RawTopPhysicalPotential432 n)(χ:Site m→Fin 3→ℝ)(B:RawTopPhysicalPotential432 m)(e:Link m)
    (A':RawTopPhysicalPotential432 n')(χ':Site m'→Fin 3→ℝ)(B':RawTopPhysicalPotential432 m')(e':Link m')
    (hB:B e=B' e')(hχL:χ e.1=χ' e'.1)(hχR:χ (advance e.1 e.2)=χ' (advance e'.1 e'.2))
    (hLocal:∀ᶠ s in 𝓝 (0:ℝ),
      rawTopOriginalCenter432 G rad (rawTopOriginalPotentialGroup432 A s) e.1=
        rawTopOriginalCenter432 H rad (rawTopOriginalPotentialGroup432 A' s) e'.1∧
      rawTopOriginalCenter432 G rad (rawTopOriginalPotentialGroup432 A s) (advance e.1 e.2)=
        rawTopOriginalCenter432 H rad (rawTopOriginalPotentialGroup432 A' s) (advance e'.1 e'.2)∧
      rawPredictor432 G (rawTopOriginalPotentialGroup432 A s) a b hδ e=
        rawPredictor432 H (rawTopOriginalPotentialGroup432 A' s) a' b' hδ' e'):
    rawTopNativeOriginalNoiseLeaf432 G rad a b hδ A χ B e=ᶠ[𝓝 (0:ℝ)]
      rawTopNativeOriginalNoiseLeaf432 H rad a' b' hδ' A' χ' B' e':=by
  filter_upwards [hLocal] with s hs
  unfold rawTopNativeOriginalNoiseLeaf432 rawTopOriginalJointBond432 rawTopOriginalCenteredBond432
    rawTopOriginalPotentialGroup432 rawTopOriginalFrameGroup432 at *
  rw [hs.1,hs.2.1,hs.2.2,hB,hχL,hχR]

/-- The literal local Taylor coefficient receiver preserves every
physical derivative order and the same factorial. -/
theorem rawTopNativeCrossPeriodNoiseLeafCoeff432(f g:ℝ→ℝ)(h:f=ᶠ[𝓝 (0:ℝ)]g)(k:ℕ):
    (iteratedFDeriv ℝ k f 0 (fun _=>1:Fin k→ℝ))/(k.factorial:ℝ)=
      (iteratedFDeriv ℝ k g 0 (fun _=>1:Fin k→ℝ))/(k.factorial:ℝ):=by
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodJointNoiseLeaf432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodNoiseLeafCoeff432
