import ActualOldNativeGaussianDetFactor432
import ActualOldNativeGaussianInactiveDet432
import ActualOldNativeGaussianPhysicalCounts432
import ActualOldNativeHaarGaussianConstant432
/-! Exact physical selected covariance determinant normalization, with
the true original active/frozen/non-tree roster and Pauli sg. Every
matrix is the same selected identity-completed physical Gram or
its actual own-window covariance. Empty reference rows explicit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable (N M:ℕ+)(L:ℕ)
local instance b1GaussianPhysicalFactorN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1GaussianPhysicalFactorM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1GaussianPhysicalFactorMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (A Aflat:Rows (Link N.val×Fin 3) R)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "Gram"=>fullSelectedGram Win A
local instance b1GaussianPhysicalFactorActive : DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree):=Classical.decEq _
local notation "Gramflat"=>fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
local notation "C"=>actualSymCovariance Gram O
theorem actualOldNativeGaussianPhysicalDetFactor432
    (hG:(Gram).PosDef)(hC:((Win).cov A).PosDef)(hF:(Gramflat).PosDef)(y:ℝ)(hy:0<y):
    let sg:=actualOldNativeHaarGaussianConstant432 y
    let nAct:=(actualOldNativeActiveLinks432 N M L sites r tree).card
    let nFro:=(actualOldNativeFrozenLinks432 N M L sites r tree).card
    let nNt:=(actualOldNativeNonTreeLinks432 N tree).card
    sg^nAct*Real.sqrt ((Win).cov A).det=
      (sg^nNt*(Real.sqrt (Gramflat).det)⁻¹)*(sg^nFro)⁻¹*
        Real.exp (-(Real.log (Gram).det-Real.log (Gramflat).det)/2+
          Real.log ((Gram)*C).det/2):=by
  let sg:=actualOldNativeHaarGaussianConstant432 y
  let nAct:=(actualOldNativeActiveLinks432 N M L sites r tree).card
  let nFro:=(actualOldNativeFrozenLinks432 N M L sites r tree).card
  let nNt:=(actualOldNativeNonTreeLinks432 N tree).card
  have hc: (C).det=((Win).cov A).det:=actualOldNativeFullGaussianCovDet432 N M L sites r tree A hG
  have hcpos:0<(C).det:=hc.symm ▸ hC.det_pos
  have hn:nNt=nAct+nFro:=actualOldNativePhysicalLinkCounts432 N M L sites r tree
  have hs:=actualOldNativeGaussianDetFactor432 (Gram) (C) (Gramflat) hG.det_pos hcpos hF.det_pos sg
      (actualOldNativeHaarGaussianConstantPos432 y hy) nAct nFro nNt hn
  dsimp only at hs
  have he:(1+((Gram)*C-1):Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)=(Gram)*C:=by abel
  rw [hc,he] at hs
  exact hs
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianPhysicalDetFactor432
