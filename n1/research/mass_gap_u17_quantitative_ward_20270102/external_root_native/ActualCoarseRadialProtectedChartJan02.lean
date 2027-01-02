import ActualCorrectedShortCurrentStaticBoundJan02
import ActualCorrectedFreshShortRadialGermJan02
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! Actual short nonzero profile provides the physical coarse
principal log chart, not a second cutoff or a global weak
field. The original compact angle and original physical chord
give the exact same logarithm radius. This discharges the
radial coarse endpoint/no-cut-locus receipt on its true
complete Cargs. Native coimport replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualChosenSeedSector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
noncomputable section

/-- Exact chosen compact logarithm angle, in the original
chord convention. Do not infer this via the ordinary
matrix-entry max norm. -/
theorem actualCorrectedPrincipalRadiusEqAngleJan02(u:SU2):
    actualCorrectedPrincipalLogRadiusJan02 u=angle u:=by
  have hθ0:0≤angle u:=Real.arccos_nonneg _
  have hθπ:angle u≤Real.pi:=Real.arccos_le_pi _
  have hs0:0≤Real.sin (angle u/2):=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs:chord u=2*Real.sin (angle u/2):=by
    have hch:=chord_sq u
    rw [←nativeAngleCos u] at hch
    have hh:=Real.cos_two_mul (angle u/2)
    rw [show 2*(angle u/2)=angle u by ring] at hh
    have hc0:0≤chord u:=Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hc0 (by positivity:0≤2*Real.sin (angle u/2))).mp
    nlinarith [Real.sin_sq_add_cos_sq (angle u/2)]
  unfold actualCorrectedPrincipalLogRadiusJan02
  rw [hs,show 2*Real.sin (angle u/2)/2=Real.sin (angle u/2) by ring,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
  ring

theorem actualCorrectedPrincipalRadiusSmallChordJan02(u:SU2)(R:ℝ)
    (hr:actualCorrectedPrincipalLogRadiusJan02 u≤2*R)(hs:2*R<Real.pi):
    chord u<2:=by
  by_contra h
  have hc:1≤chord u/2:=by linarith
  unfold actualCorrectedPrincipalLogRadiusJan02 at hr
  rw [Real.arcsin_of_one_le hc] at hr
  linarith

theorem actualProtectedCompactLogCoordCapJan02(u:SU2)(R:ℝ)
    (hr:actualCorrectedPrincipalLogRadiusJan02 u≤2*R)(hs:2*R<Real.pi)
    (c:Fin 3):
    |actualOldCompactLogVector432 u c|≤2*R:=by
  have hc:=actualCorrectedPrincipalRadiusSmallChordJan02 u R hr hs
  exact (actualOldCompactLogCoordLeAngle432 u hc c).trans
    (by simpa [actualCorrectedPrincipalRadiusEqAngleJan02] using hr)

private theorem actualListProductNonzeroAtCoarseJan02 {I:Type}(f:I→ℝ)
    (l:List I)(h:(l.map f).prod≠0)(i:I)(hi:i∈l):f i≠0:=by
  induction l with
  | nil=>simp at hi
  | cons a t ih=>
    simp only [List.map_cons,List.prod_cons,mul_ne_zero_iff] at h
    rcases List.mem_cons.mp hi with rfl|ht
    · exact h.1
    · exact ih h.2 ht

variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" =>ActualFirstSignedChannel432
local notation "F" =>RegisteredFace N.val
local notation "B" =>RegisteredBond M.val
local notation "C" =>RegisteredFace M.val
local notation "K" =>RegisteredComplement M.val
local notation "RR" =>ActualOldAllChannelInputRow432 N M
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (Dcopy:H→ActualSixPhysicalRows851.Rows F B C K)
variable (selected:H→InputRow F B→Bool)(localRows:Finset RR)

theorem actualShortAffineOuterCoarseRadiusJan02
    (V:Config M.val)(g:Site M.val→SU2)(χ:ℝ→ℝ)(R:ℝ)
    (active:Link N.val→Bool)(Cargs:List (Link M.val))(Fargs:List (Link N.val))
    (z:A.used→ℝ)(hR:0<R)(hcut:∀x,4≤x→χ x=0)
    (hout:actualCorrectedShortAffineProfileJan02 A Dcopy selected localRows
      V g χ R active Cargs Fargs z≠0)
    (e:Link M.val)(he:e∈Cargs):
    actualCorrectedAxialRadiusJan02 V g e≤2*R:=by
  unfold actualCorrectedShortAffineProfileJan02 at hout
  have hc:= (mul_ne_zero_iff.mp hout).1
  have hn:=actualListProductNonzeroAtCoarseJan02
    (fun e=>smallProfile χ R (actualCorrectedAxialRadiusJan02 V g e)) Cargs hc e he
  exact actualSmallProfileUpper χ R (actualCorrectedAxialRadiusJan02 V g e) hR hcut hn

/-- The direct local determinant profile has the same coarse
argument protector (and potentially no fine arguments). -/
theorem actualShortOuterCoarseRadiusJan02
    (V:Config M.val)(g:Site M.val→SU2)(χ:ℝ→ℝ)(R:ℝ)
    (active:Link N.val→Bool)(Cargs:List (Link M.val))(Fargs:List (Link N.val))
    (z:A.used→ℝ)(hR:0<R)(hcut:∀x,4≤x→χ x=0)
    (hout:actualCorrectedShortProfileJan02 A V g χ R active Cargs Fargs z≠0)
    (e:Link M.val)(he:e∈Cargs):
    actualCorrectedAxialRadiusJan02 V g e≤2*R:=by
  unfold actualCorrectedShortProfileJan02 at hout
  have hc:=(mul_ne_zero_iff.mp hout).1
  have hn:=actualListProductNonzeroAtCoarseJan02
    (fun e=>smallProfile χ R (actualCorrectedAxialRadiusJan02 V g e)) Cargs hc e he
  exact actualSmallProfileUpper χ R (actualCorrectedAxialRadiusJan02 V g e) hR hcut hn

/-- On the actual active embedding the profile controls fine
arguments. An inactive listed argument has exactly zero physical
short coordinate by the original held-coordinate outside-window
identity; it must not be treated as a new active Gaussian color. -/
theorem actualProtectedShortAffineFineRadiusAllJan02
    (V:Config M.val)(g:Site M.val→SU2)(χ:ℝ→ℝ)(R:ℝ)
    (active:Link N.val→Bool)(Cargs:List (Link M.val))(Fargs:List (Link N.val))
    (z:A.used→ℝ)(hR:0<R)(hcut:∀x,4≤x→χ x=0)
    (hEmbed:∀i:I,active (A.w.loc i).1=true)
    (hout:actualCorrectedShortAffineProfileJan02 A Dcopy selected localRows
      V g χ R active Cargs Fargs z≠0)
    (e:Link N.val)(he:e∈Fargs):
    actualCorrectedShortAffineRadiusJan02 A Dcopy selected localRows z e≤2*R:=by
  by_cases hact:active e=true
  · exact actualShortAffineOuterRadiusBoundJan02 A Dcopy selected localRows V g χ R
      active Cargs Fargs z hR hcut hout e he hact
  · have hz:∀c:Fin 3,actualCorrectedShortAffineCoordinateJan02 A Dcopy selected localRows z (e,c)=0:=by
      intro c
      apply actualShortAffineCoordinateOutsideJan02 A Dcopy selected localRows z
      rintro ⟨i,hi⟩
      exact hact (by simpa [hi] using hEmbed i)
    unfold actualCorrectedShortAffineRadiusJan02
    simp [hz]
    positivity

/-- The actual original coarse physical endpoint at s=1, and
no-cut-locus for every recorded actual argument, follow from
the actual profile rather than an unrelated global weak chart. -/
theorem actualRadialCoarseEndpointFromAffineProfileJan02
    (V:Config M.val)(g:Site M.val→SU2)(χ:ℝ→ℝ)(R:ℝ)
    (active:Link N.val→Bool)(Cargs:Finset (Link M.val))(Fargs:List (Link N.val))
    (z:A.used→ℝ)(hR:0<R)(hs:2*R<Real.pi)(hcut:∀x,4≤x→χ x=0)
    (hout:actualCorrectedShortAffineProfileJan02 A Dcopy selected localRows
      V g χ R active Cargs.toList Fargs z≠0):
    actualCorrectedRadialCoarseJan02 V g Cargs 1=V:=by
  apply actualCorrectedRadialCoarseOneJan02
  intro e he
  exact actualCorrectedPrincipalRadiusSmallChordJan02 _ R
    (actualShortAffineOuterCoarseRadiusJan02 A Dcopy selected localRows V g χ R
      active Cargs.toList Fargs z hR hcut hout e (Finset.mem_toList.mpr he)) hs

theorem actualRadialCoarseEndpointFromPlainProfileJan02
    (V:Config M.val)(g:Site M.val→SU2)(χ:ℝ→ℝ)(R:ℝ)
    (active:Link N.val→Bool)(Cargs:Finset (Link M.val))(Fargs:List (Link N.val))
    (z:A.used→ℝ)(hR:0<R)(hs:2*R<Real.pi)(hcut:∀x,4≤x→χ x=0)
    (hout:actualCorrectedShortProfileJan02 A V g χ R active Cargs.toList Fargs z≠0):
    actualCorrectedRadialCoarseJan02 V g Cargs 1=V:=by
  apply actualCorrectedRadialCoarseOneJan02
  intro e he
  exact actualCorrectedPrincipalRadiusSmallChordJan02 _ R
    (actualShortOuterCoarseRadiusJan02 A V g χ R active Cargs.toList Fargs
      z hR hcut hout e (Finset.mem_toList.mpr he)) hs

end
end Step17Source.Occupied.Marked
