import ActualIntrinsicPhysicalCDecodeJan02
import ActualIntrinsicHardHoldInsertionJan02
import ActualCorrectedCurrentNonratioJan02

/-! Original current hard profile conventions and actual raw
Mayer zero identities. The genuine numerical C/optional
selected role remains fixed; no optional factor is inserted
on a protected short branch. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open Step17Source.Occupied.ExplicitRawC234Jan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
noncomputable section
variable {N M:ℕ+}{I RR Q Seed:Type}
 [Fintype I][DecidableEq I][Fintype RR][Fintype Seed][DecidableEq Q]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)

theorem actualCorrectedHardReadFreshExactJan02(cchart t:ℝ)
    (active:Link N.val→Bool)(raw:Finset (Link N.val))(z:A.used→ℝ):
    actualCorrectedHardReadProfileJan02 A actualFreshSmoothPlateauJan02 cchart t active raw z=
      actualOldOccupiedHardProduct432 A
        (actualFreshHardRadiusJan02 (Link:=Link N.val) cchart t)
        (raw.filter (fun e=>active e=true)) z:=by
  unfold actualCorrectedHardReadProfileJan02 actualOldOccupiedHardProduct432
  apply Finset.prod_congr rfl
  intro e he
  simp [actualCorrectedHardLinkProfileJan02,actualFreshHardRadiusJan02,
    actualFreshSmoothRadiusProfileJan02,smallProfile,actualOldOneUsedLinkRadius432,
    actualOldOccupiedHeldPhysicalRadius432,mul_assoc]

/-- Original raw C exponent uses its hard profile once. This
exact zero identity includes the branch good=false; there
is no division by the hard product or a zero scalar. -/
theorem actualRawCScalarHardZeroJan02(good:Bool)(pref value:ℂ):
    Complex.exp (selectedScalarExponent false good 0 0 pref value)-1=0:=by
  cases good <;> simp [selectedScalarExponent]

variable (L:ℕ)(r Cj:ℝ)(record:Q→ActualCScalarRecord N)
variable (declared:(q:Q)→ActualCDeclaredGeometry A.cut (record q))
variable (extra:ActualCExtraShortRead (M:=M) L r Cj A.cut record declared)
variable (tree:Link N.val→Bool)(sites:Seed→Finset (NativeSite M.val))
variable (hull:Q→ActualOldOccupiedShortAxialHull432 N M)
variable (V:Config M.val)(v:ActualPhysicalRowScalars)(β:ℂ)
variable (χhard:Link N.val→ℝ→ℝ)(χout:ℝ→ℝ)(CL:ℝ)(dout:ℕ)
variable (q:Q)(z:A.used→ℝ)
variable (hBranch:false=actualCScalarShort L r Cj A.cut record declared extra tree sites q)
variable (hComplete:∀i,(A.w.loc i).1∈(declared q).rawReads→i∈A.used)
local notation "G"=>actualIntrinsicCGuardGeometryJan02 A
  (fun _:Unit=>record q) (fun _=>declared q) (fun _=>hComplete)

/-- The actual canonical physical C raw branch returns a
genuine some 0 if its original hard product vanishes.
Presence remains true and the numbered label is not removed. -/
theorem actualIntrinsicCRawMayerHardZeroJan02
    (h:actualCRawHard A G χhard () z=0):
    actualIntrinsicCMayerJan02 A L r Cj record declared extra tree sites hull
      V v β χhard χout CL dout q false z=some 0:=by
  unfold actualIntrinsicCMayerJan02
  rw [if_pos hBranch]
  simp only [Bool.false_eq_true,if_false,dif_pos hComplete]
  rw [h]
  congr 1
  exact actualRawCScalarHardZeroJan02 _ _ _

end
end Step17Source.Occupied.Marked
