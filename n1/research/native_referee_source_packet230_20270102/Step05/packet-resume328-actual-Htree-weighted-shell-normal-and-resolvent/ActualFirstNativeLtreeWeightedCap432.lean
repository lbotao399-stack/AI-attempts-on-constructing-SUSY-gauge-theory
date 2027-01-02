import ActualFirstNativeUncutLtreeWeighted432

/-! Before-period exact weighted row/column sum of the literal first
active Ltree matrix, using the same physical anchors and active slots.
Both finite sums restricted to actual nonzero entries and actual
root reach, no ambient volume. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite (N*2).val):=nativeCoarseMetric (N*2).val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeLtreeWeightCost432(L P:ℕ)(κ ρ:ℝ):ℝ:=
    (2*(actualFirstNativeLtreeReach432 L P:ℝ)+1)^4*(12+(Fintype.card ActualFirstNativeUncutRowLabel432:ℝ))*
    (Real.exp (ρ*(actualFirstNativeLtreeReach432 L P:ℝ))*actualFirstNativeLtreePointCap432 L P κ)

theorem actualFirstNativeLtreeWeightedCap432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)(P:ℕ)(hPatch:∀h x i,|(S h).lift x i|≤(P:ℤ))
    (κ ρ:ℝ)(hρ:0≤ρ):
    rawTopNativeRectCap432
      (fun r=>toNativeSite (actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r))
      (fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1)
      ρ (actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F) (actualFirstNativeLtreeWeightCost432 L P κ ρ):=by
  classical
  let A:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
  let R:=actualFirstNativeLtreeReach432 L P
  let C:=actualFirstNativeLtreePointCap432 L P κ
  let K:=Real.exp (ρ*(R:ℝ))*C
  let a:=fun r:ActualFirstNativeUncutRow432 N M=>toNativeSite (actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r)
  let b:=fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1
  have hC:0≤C:=by unfold C actualFirstNativeLtreePointCap432;positivity
  have hK:0≤K:=by positivity
  have hLoc(r:ActualFirstNativeUncutRow432 N M)(j:↥(actualFirstNativeTreeActive432 N F))(hne:A r j≠0):
      ∃p:List Step,p.length≤R ∧ endSigned (actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r) p=j.val.1.1:=
    actualFirstNativeUncutLtreeEntryLocal432 N M L J hL hNM cutF cutN S F P hPatch κ r j hne
  have hWeight(r:ActualFirstNativeUncutRow432 N M)(j:↥(actualFirstNativeTreeActive432 N F))(hne:A r j≠0):
      rawTopNativeRectWeight432 a b ρ A r j≤K:=by
    obtain ⟨p,hp,he⟩:=hLoc r j hne
    have hd:=actualFirstNativePathMetric432 (actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r) p
    rw [he] at hd
    have hd':dist (a r) (b j)≤(R:ℝ):=hd.trans (by exact_mod_cast hp)
    unfold rawTopNativeRectWeight432
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd' hρ))
      (actualFirstNativeUncutLtreeEntryCap432 N M L J hL hNM cutF cutN S F P hPatch κ r j) (abs_nonneg _) (Real.exp_nonneg _)
  change rawTopNativeRectCap432 a b ρ A _
  refine ⟨?_,?_,?_⟩
  · unfold actualFirstNativeLtreeWeightCost432 actualFirstNativeLtreePointCap432;positivity
  · intro r
    let S0:=Finset.univ.filter fun j:↥(actualFirstNativeTreeActive432 N F)=>A r j≠0
    have hS0:S0⊆Finset.univ.filter (fun j:↥(actualFirstNativeTreeActive432 N F)=>j.val.1.1∈actualFirstNativePathBall432 (actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r) R):=by
      intro j hj
      obtain ⟨p,hp,he⟩:=hLoc r j (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ actualFirstNativePathBallMem432 _ _ p hp⟩
    have hs:S0.card≤(2*R+1)^4*12:=(Finset.card_le_card hS0).trans (actualFirstNativeUncutLtreeColLocalCount432 N F _ R)
    have hsum:(∑j,rawTopNativeRectWeight432 a b ρ A r j)=∑j∈S0,rawTopNativeRectWeight432 a b ρ A r j:=by
      symm
      unfold S0
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h:A r j=0 <;> simp [h,rawTopNativeRectWeight432]
    rw [hsum]
    calc
      _≤∑j∈S0,K:=Finset.sum_le_sum (fun j hj=>hWeight r j (Finset.mem_filter.mp hj).2)
      _=(S0.card:ℝ)*K:=by simp [nsmul_eq_mul]
      _≤((2*(R:ℝ)+1)^4*12)*K:=mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hK
      _≤actualFirstNativeLtreeWeightCost432 L P κ ρ:=by
        unfold actualFirstNativeLtreeWeightCost432
        change _≤ (2*(R:ℝ)+1)^4*(12+(Fintype.card ActualFirstNativeUncutRowLabel432:ℝ))*K
        have hlabel:(0:ℝ)≤(Fintype.card ActualFirstNativeUncutRowLabel432:ℝ):=by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlabel) (by positivity)) hK
  · intro j
    let S0:=Finset.univ.filter fun r:ActualFirstNativeUncutRow432 N M=>A r j≠0
    have hS0:S0⊆Finset.univ.filter (fun r:ActualFirstNativeUncutRow432 N M=>actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r∈actualFirstNativePathBall432 j.val.1.1 R):=by
      intro r hr
      obtain ⟨p,hp,he⟩:=hLoc r j (Finset.mem_filter.mp hr).2
      have hp':(reverseGaugeRoute p).length≤R:=by rw [actualFirstNativeReverseLength432];exact hp
      have he':endSigned j.val.1.1 (reverseGaugeRoute p)=actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r:=by rw [←he,actualGaugeReverseEnd]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he' ▸ actualFirstNativePathBallMem432 _ _ _ hp'⟩
    have hs:S0.card≤(2*R+1)^4*Fintype.card ActualFirstNativeUncutRowLabel432:=(Finset.card_le_card hS0).trans (actualFirstNativeUncutRowAnchorCount432 N M L hL hNM cutF cutN _ R)
    have hsum:(∑r,rawTopNativeRectWeight432 a b ρ A r j)=∑r∈S0,rawTopNativeRectWeight432 a b ρ A r j:=by
      symm
      unfold S0
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases h:A r j=0 <;> simp [h,rawTopNativeRectWeight432]
    rw [hsum]
    calc
      _≤∑r∈S0,K:=Finset.sum_le_sum (fun r hr=>hWeight r j (Finset.mem_filter.mp hr).2)
      _=(S0.card:ℝ)*K:=by simp [nsmul_eq_mul]
      _≤((2*(R:ℝ)+1)^4*(Fintype.card ActualFirstNativeUncutRowLabel432:ℝ))*K:=mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hK
      _≤actualFirstNativeLtreeWeightCost432 L P κ ρ:=by
        unfold actualFirstNativeLtreeWeightCost432
        change _≤ (2*(R:ℝ)+1)^4*(12+(Fintype.card ActualFirstNativeUncutRowLabel432:ℝ))*K
        let D:ℝ:=(Fintype.card ActualFirstNativeUncutRowLabel432:ℝ)
        change ((2*(R:ℝ)+1)^4*D)*K≤(2*(R:ℝ)+1)^4*(12+D)*K
        have hD:D≤12+D:=le_add_of_nonneg_left (by norm_num)
        have hR:0≤(2*(R:ℝ)+1)^4:=by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hR) hK
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeLtreeWeightedCap432
