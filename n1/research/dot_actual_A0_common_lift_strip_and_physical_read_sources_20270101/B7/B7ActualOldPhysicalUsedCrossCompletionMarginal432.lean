import B7ActualOldPhysicalUsedCrossCompletionGeometry432
import ActualLemma11UsedMarginalExtraction432

/-! Actual same physical Used marginal across two different
global active subtypes. The common finite index is exactly
the physical raw-link color union plus explicit Z, not an
invented Gaussian coordinate set. Same physical local covariance
gives same principal-covariance-inverse/y and normalized complex
density after the literal coordinate permutation. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01
open Matrix MeasureTheory
noncomputable section
variable (N M:ℕ+)(L:ℕ)(r:ℝ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {S1 S2 RR:Type}[Fintype S1][Fintype S2][Fintype RR]
variable (sites1:S1→Finset (NativeSite M.val))(sites2:S2→Finset (NativeSite M.val))
variable (tree1 tree2:Link N.val→Bool)
local notation "Act1"=>ActualOldOrdinaryActiveCol432 N M L sites1 r tree1
local notation "Act2"=>ActualOldOrdinaryActiveCol432 N M L sites2 r tree2
local notation "w1"=>actualOldOrdinaryNativeWindows432 N M L sites1 r tree1
local notation "w2"=>actualOldOrdinaryNativeWindows432 N M L sites2 r tree2
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable (Sraw:Finset (Link N.val))(Zphysical:Finset Col)
variable (hActive:∀q∈actualOldPhysicalUsedOperand432 N Sraw Zphysical,
  actualActiveLink sites1 L r tree1 q.1=actualActiveLink sites2 L r tree2 q.1)
local notation "J"=> ↥(actualOldPhysicalUsedCommon432 N M L r sites1 tree1 Sraw Zphysical)
local notation "e1"=>actualOldPhysicalUsedEmbedLeft432 N M L r sites1 tree1 Sraw Zphysical
local notation "e2"=>actualOldPhysicalUsedEmbedRight432 N M L r sites1 sites2 tree1 tree2 Sraw Zphysical hActive
local notation "U1"=>actualOldComponentCoordinates432 w1 Sraw
  (Finset.univ.filter fun k:Act1=>k.val∈Zphysical)
local notation "U2"=>actualOldComponentCoordinates432 w2 Sraw
  (Finset.univ.filter fun k:Act2=>k.val∈Zphysical)

def actualOldPhysicalUsedLeftEquiv432:J≃U1:=
  Equiv.ofBijective
    (fun j=>⟨e1 j,(actualOldPhysicalUsedLeftRange432 N M L r sites1 tree1 Sraw Zphysical
      (e1 j)).mp ⟨j,rfl⟩⟩)
    ⟨fun a b h=>e1.injective (congrArg Subtype.val h),fun i=>by
      obtain ⟨j,hj⟩:=(actualOldPhysicalUsedLeftRange432 N M L r sites1 tree1 Sraw Zphysical i.val).mpr i.property
      exact ⟨j,Subtype.ext hj⟩⟩

def actualOldPhysicalUsedRightEquiv432:J≃U2:=
  Equiv.ofBijective
    (fun j=>⟨e2 j,(actualOldPhysicalUsedRightRange432 N M L r sites1 sites2 tree1 tree2
      Sraw Zphysical hActive (e2 j)).mp ⟨j,rfl⟩⟩)
    ⟨fun a b h=>e2.injective (congrArg Subtype.val h),fun i=>by
      obtain ⟨j,hj⟩:=(actualOldPhysicalUsedRightRange432 N M L r sites1 sites2 tree1 tree2
        Sraw Zphysical hActive i.val).mpr i.property
      exact ⟨j,Subtype.ext hj⟩⟩
local notation "E1"=>actualOldPhysicalUsedLeftEquiv432 N M L r sites1 tree1 Sraw Zphysical
local notation "E2"=>actualOldPhysicalUsedRightEquiv432 N M L r sites1 sites2 tree1 tree2 Sraw Zphysical hActive
variable (A P:Rows Col RR)
variable (hCovEq:∀i j:J,w1.cov A (e1 i) (e1 j)=w2.cov P (e2 i) (e2 j))

theorem actualOldPhysicalUsedCovarianceReindexEq432:
    ((actualUsedCoordinateWindow w1 U1).cov A).submatrix E1 E1=
      ((actualUsedCoordinateWindow w2 U2).cov P).submatrix E2 E2:=by
  ext i j
  exact hCovEq i j

variable (y:ℝ)
theorem actualOldPhysicalUsedPrecisionReindexEq432:
    (actualHeldLocalPrecision w1 A U1 y).submatrix E1 E1=
      (actualHeldLocalPrecision w2 P U2 y).submatrix E2 E2:=by
  unfold actualHeldLocalPrecision
  simp only [Matrix.submatrix_smul,←Matrix.inv_submatrix_equiv]
  rw [actualOldPhysicalUsedCovarianceReindexEq432 N M L r sites1 sites2 tree1 tree2
    Sraw Zphysical hActive A P hCovEq]

/-- Real integration variables of the very same normalized
complex used density are permuted, not refitted. Exact
positive definiteness receipts are from the actual selected
covariance (original corrected rows). -/
theorem actualOldPhysicalUsedDensityReindexEq432
    (h1:(actualHeldLocalPrecision w1 A U1 y).PosDef)
    (h2:(actualHeldLocalPrecision w2 P U2 y).PosDef)
    (β:ℂ)(hβ:0<β.re)(z:J→ℝ):
    actualComplexDensity (actualHeldLocalPrecision w1 A U1 y) β (z∘E1.symm)=
      actualComplexDensity (actualHeldLocalPrecision w2 P U2 y) β (z∘E2.symm):=by
  rw [actualComplexDensityReindex _ h1 E1 β hβ z,
      actualComplexDensityReindex _ h2 E2 β hβ z,
      actualOldPhysicalUsedPrecisionReindexEq432 N M L r sites1 sites2 tree1 tree2
        Sraw Zphysical hActive A P hCovEq y]

/-- Same physical Used conditional numerical coefficient after
one actual normalized Gaussian integration. No additional
outer tags, frozen Haar or ξ average is taken here. Equality
of the full literal finite coefficient under physical coordinate
reindex must be supplied by its complete read source. -/
theorem actualOldPhysicalUsedConditionalIntegralReadEq432
    (h1:(actualHeldLocalPrecision w1 A U1 y).PosDef)
    (h2:(actualHeldLocalPrecision w2 P U2 y).PosDef)
    (β:ℂ)(hβ:0<β.re)(F1:(U1→ℝ)→ℂ)(F2:(U2→ℝ)→ℂ)
    (hF:∀z:J→ℝ,F1 (z∘E1.symm)=F2 (z∘E2.symm)):
    (∫z:U1→ℝ,F1 z*actualComplexDensity (actualHeldLocalPrecision w1 A U1 y) β z)=
      ∫z:U2→ℝ,F2 z*actualComplexDensity (actualHeldLocalPrecision w2 P U2 y) β z:=by
  let p1:=volume_measurePreserving_piCongrLeft (fun _ : U1=>ℝ) E1
  let p2:=volume_measurePreserving_piCongrLeft (fun _ : U2=>ℝ) E2
  rw [←p1.integral_comp',←p2.integral_comp']
  apply integral_congr_ae
  filter_upwards [] with z
  exact congrArg₂ (·*·) (hF z)
    (actualOldPhysicalUsedDensityReindexEq432 N M L r sites1 sites2 tree1 tree2
      Sraw Zphysical hActive A P hCovEq y h1 h2 β hβ z)

end
end Step17Source.Occupied.Marked
