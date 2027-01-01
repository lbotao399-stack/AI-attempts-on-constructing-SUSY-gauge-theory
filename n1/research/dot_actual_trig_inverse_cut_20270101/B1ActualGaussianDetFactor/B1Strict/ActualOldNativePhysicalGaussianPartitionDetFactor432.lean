import ActualOldNativeGaussianPhysicalDetFactor432
import ActualOldNativeHaarGaussianPartitionFactor432
/-! Exact original physical selected active Gaussian partition
combined with true non-tree/frozen counts and determinant factor.
The unscaled active covariance here is the actual Win.cov; physical
link input angle is g times held z. No comparison-Gaussian tilt. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
 XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4000000
variable (N M:ℕ+)(L:ℕ)
local instance b1PhysicalPartitionFactorN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1PhysicalPartitionFactorM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1PhysicalPartitionFactorMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (A Aflat:Rows (Link N.val×Fin 3) R)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "Gram"=>fullSelectedGram Win A
local instance b1PhysicalPartitionFactorActive : DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree):=Classical.decEq _
local notation "Gramflat"=>fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
local notation "C"=>actualSymCovariance Gram O
theorem actualOldNativePhysicalGaussianPartitionDetFactor432
    (hG:(Gram).PosDef)(hC:((Win).cov A).PosDef)(hF:(Gramflat).PosDef)(y:ℝ)(hy:0<y):
    let sg:=actualOldNativeHaarGaussianConstant432 y
    let nAct:=(actualOldNativeActiveLinks432 N M L sites r tree).card
    let nFro:=(actualOldNativeFrozenLinks432 N M L sites r tree).card
    let nNt:=(actualOldNativeNonTreeLinks432 N tree).card
    (((Real.sqrt y)⁻¹)^3*actualOldNativePauliDensity432 0)^nAct*
      originalGaussianPartition944 ((Win).cov A)⁻¹=
      (sg^nNt*(Real.sqrt (Gramflat).det)⁻¹)*(sg^nFro)⁻¹*
        Real.exp (-(Real.log (Gram).det-Real.log (Gramflat).det)/2+
          Real.log ((Gram)*C).det/2):=by
  let nAct:=(actualOldNativeActiveLinks432 N M L sites r tree).card
  have hc:Fintype.card (ActualOldOrdinaryActiveCol432 N M L sites r tree)=3*nAct:=
    actualOldNativePhysicalActiveColorCount432 N M L sites r tree
  have h:=actualOldNativeHaarGaussianPartitionFactor432 ((Win).cov A) hC nAct hc y hy
  exact h.trans (actualOldNativeGaussianPhysicalDetFactor432 N M L sites r tree A Aflat hG hC hF y hy)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalGaussianPartitionDetFactor432
