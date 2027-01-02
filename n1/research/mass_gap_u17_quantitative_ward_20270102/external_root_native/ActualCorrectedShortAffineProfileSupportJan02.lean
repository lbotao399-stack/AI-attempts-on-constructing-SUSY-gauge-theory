import ActualCorrectedShortAffineGermJan02
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! Nonzero support of the actual master short affine profile.
Important: smallProfile uses the SQUARED normalized argument,
unlike some other original direct outer products. This receipt
supplies physical angle/no-cut-locus, and the actual fine affine
radius, with no arbitrary independent profile callback. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualChosenSeedSector851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "RR" => ActualOldAllChannelInputRow432 N M
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (Dcopy:H→ActualSixPhysicalRows851.Rows F B (RegisteredFace M.val) (RegisteredComplement M.val))
variable (selected:H→InputRow F B→Bool)(localRows:Finset RR)
variable (V:Config M.val)(g:Site M.val→SU2)(χ:ℝ→ℝ)(R:ℝ)
variable (active:Link N.val→Bool)(Cargs:List (Link M.val))(Fargs:List (Link N.val))
variable (z:A.used→ℝ)

theorem actualCorrectedShortProfileListZeroJan02(xs:List ℝ)(h:0∈xs):xs.prod=0:=by
  induction xs with
  | nil=>simp at h
  | cons x xs ih=>
    rcases List.mem_cons.mp h with he|ht
    · simp [he]
    · simp [ih ht]

/-- The actual whole short affine profile contains the SAME one
factor at each genuine complete coarse/fine argument occurrence.
The support cutoff >=4 is on the squared normalized argument. -/
theorem actualCorrectedShortAffineProfileNonzeroRadiusJan02
    (hR:0<R)(hZero:∀u:ℝ,4≤u→χ u=0)
    (h:actualCorrectedShortAffineProfileJan02 A Dcopy selected localRows
      V g χ R active Cargs Fargs z≠0):
    (∀e∈Cargs,actualCorrectedAxialRadiusJan02 V g e<2*R) ∧
      (∀e∈Fargs,active e=true→
        actualCorrectedShortAffineRadiusJan02 A Dcopy selected localRows z e<2*R):=by
  constructor
  · intro e he
    by_contra hn
    have hq:2≤actualCorrectedAxialRadiusJan02 V g e/R:=
      (le_div_iff₀ hR).mpr (le_of_not_gt hn)
    have hz:smallProfile χ R (actualCorrectedAxialRadiusJan02 V g e)=0:=by
      unfold smallProfile
      apply hZero
      nlinarith
    have hm:(0:ℝ)∈Cargs.map (fun e=>smallProfile χ R (actualCorrectedAxialRadiusJan02 V g e)):=
      List.mem_map.mpr ⟨e,he,hz⟩
    exact h (by simp [actualCorrectedShortAffineProfileJan02,
      actualCorrectedShortProfileListZeroJan02 _ hm])
  · intro e he ha
    by_contra hn
    have hq:2≤actualCorrectedShortAffineRadiusJan02 A Dcopy selected localRows z e/R:=
      (le_div_iff₀ hR).mpr (le_of_not_gt hn)
    have hz:smallProfile χ R (if active e then actualCorrectedShortAffineRadiusJan02 A Dcopy selected localRows z e else 0)=0:=by
      simp only [ha,if_true,smallProfile]
      apply hZero
      nlinarith
    have hm:(0:ℝ)∈Fargs.map (fun e=>smallProfile χ R
      (if active e then actualCorrectedShortAffineRadiusJan02 A Dcopy selected localRows z e else 0)):=
      List.mem_map.mpr ⟨e,he,hz⟩
    exact h (by simp [actualCorrectedShortAffineProfileJan02,
      actualCorrectedShortProfileListZeroJan02 _ hm])

/-- Literal compact chord universality, same original native
primitive as actualOldNativeCompactChordLeTwo432. -/
theorem actualCorrectedProfileChordLeTwoJan02(U:SU2):chord U≤2:=by
  have h:=chord_sq U
  have hn:=physicalUnitNorm U
  have h0:0≤chord U:=Real.sqrt_nonneg _
  have h1:-1≤(fundamental U 0 0).re:=by
    nlinarith [sq_nonneg (fundamental U 0 0).im,sq_nonneg (fundamental U 0 1).re,
      sq_nonneg (fundamental U 0 1).im]
  nlinarith

/-- A strict principal log-radius margin excludes chord=2,
where this exact radius equals pi. -/
theorem actualCorrectedLogRadiusLtPiChordLtTwoJan02(U:SU2)
    (h:actualCorrectedPrincipalLogRadiusJan02 U<Real.pi):chord U<2:=by
  by_contra hn
  have he:chord U=2:=le_antisymm (actualCorrectedProfileChordLeTwoJan02 U) (le_of_not_gt hn)
  have hp:actualCorrectedPrincipalLogRadiusJan02 U=Real.pi:=by
    unfold actualCorrectedPrincipalLogRadiusJan02
    rw [he]
    norm_num [Real.arcsin_one]
  rw [hp] at h
  exact (lt_irrefl _ h)

theorem actualCorrectedShortAffineProfileCoarseChartJan02
    (hR:0<R)(hSmall:2*R<Real.pi)(hZero:∀u:ℝ,4≤u→χ u=0)
    (h:actualCorrectedShortAffineProfileJan02 A Dcopy selected localRows
      V g χ R active Cargs Fargs z≠0):
    ∀e∈Cargs,chord (g e.1*V e*(g (advance e.1 e.2))⁻¹)<2:=by
  intro e he
  have hr:actualCorrectedAxialRadiusJan02 V g e<Real.pi:=
    ((actualCorrectedShortAffineProfileNonzeroRadiusJan02 A Dcopy selected localRows
      V g χ R active Cargs Fargs z hR hZero h).1 e he).trans hSmall
  exact actualCorrectedLogRadiusLtPiChordLtTwoJan02 _ hr

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCorrectedShortAffineProfileCoarseChartJan02
