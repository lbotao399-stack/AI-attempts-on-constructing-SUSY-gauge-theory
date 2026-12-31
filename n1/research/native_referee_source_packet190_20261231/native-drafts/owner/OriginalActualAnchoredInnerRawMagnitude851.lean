import OriginalActualAnchoredInnerChosenCount851
import OriginalActualLocalOwnerClosureRawMagnitude851
import OriginalActualInnerUnionMagnitude851

/-! Actual component raw reserve receiver at the first literal compound
or ordinary chart. It consumes precisely the existing numerical raw
price and actual physical chosen threshold subset, never identifies
different geometry or independent owner energy. Source only. -/
namespace XuGap.ActualAnchoredInnerRawMagnitude851
open ActualInnerOwnerRefinement851 ActualChosenSeedSector851 ActualLocalOwnerRawSeed851
 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualOwnerEnergyBinding851
 ActualNativeOwnerRawReserve851 ActualOwnerAllFlaggedMagnitude851
 ActualInnerUnionMagnitude851 ActualAnchoredInnerChosenCount851
noncomputable section
variable {Y F B C K Flag:Type}[PseudoMetricSpace Y][Fintype Y]
 [Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
variable (sites:actualChosenSeeds Sf Sn Bad→Finset Y)
variable (r:ℝ)(A:ActualInnerComponent sites r)

theorem actualAnchoredInnerRawMagnitude (hr:0≤r)
   (fine:F→Y)(noise:B→Y)(flag:Flag→Y)(coarse:C→Y)(compl:K→Y)
   (ha:∀ s:actualChosenSeeds Sf Sn Bad,Sum.elim fine (Sum.elim noise flag) s.val∈sites s)
   (δ W c μ:ℝ)(hc:0≤c)
   (hf:∀ p∈Sf,δ*X.t≤chord (X.fineGroup p))
   (hn:∀ b∈Sn,W*X.t≤chord (X.noiseGroup b))
   (hRaw:
     let own:=actualInnerMask sites r A
     let Af:=rawOwned own fine
     let Ab:=rawOwned own noise
     let Ac:=rawOwned own coarse
     let Ak:=rawOwned own compl
     let G:=(payload Sf Sn Bad sites r A).toRight.toRight
     c*X.t^2*(actualN X Af Ab G δ W:ℝ)+μ*X.t*flaggedMagnitude X Ac ≤
       rawOwner X Af Ab Ac Ak):
   c*X.t^2*((actualInnerSeeds sites r A).card:ℝ)+
       μ*X.t*ownedFlaggedMagnitude X (actualInnerMask sites r A) coarse≤
     rawOwnedEnergy (actualInnerMask sites r A) fine noise coarse compl X.eval:=by
  classical
  have hN:=actualAnchoredChosenCountNativeSuperset X Sf Sn Bad sites r A hr fine noise flag ha δ W hf hn
  dsimp only at hN hRaw
  have hN' : ((actualInnerSeeds sites r A).card:ℝ) ≤
      (actualN X (rawOwned (actualInnerMask sites r A) fine)
        (rawOwned (actualInnerMask sites r A) noise)
        (payload Sf Sn Bad sites r A).toRight.toRight δ W:ℝ) := by exact_mod_cast hN
  have hmul:=mul_le_mul_of_nonneg_left hN' (mul_nonneg hc (sq_nonneg X.t))
  unfold ownedFlaggedMagnitude
  have hh:=add_le_add_right hmul (μ*X.t*flaggedMagnitude X (rawOwned (actualInnerMask sites r A) coarse))
  exact hh.trans (by simpa [rawOwner,rawOwnedEnergy] using hRaw)
end
end XuGap.ActualAnchoredInnerRawMagnitude851
#print axioms XuGap.ActualAnchoredInnerRawMagnitude851.actualAnchoredInnerRawMagnitude
