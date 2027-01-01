import B7ActualOldChronologicalOneUsedStage432
import ActualOldOwnerProfileFactors432
import ActualOldReverseHeldWeightedAffineOwnerValues432
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual old short regular Haar ratio, outside original global
H304. One true physical 3-color regular coordinate at a stored
link, same actual selected affine mean plus gZ. Analytic
log(j(a)/j(0)), not a fresh probability density or β term.
Broad chart density and frozen normalization remain separate.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I RR Seed:Type}
  [Fintype I][DecidableEq I][Fintype RR][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)

/-- Actual source regular stored-link roster; the original
regularHaarRatio mandatory radius is H304, on true both
projected link endpoints. No numerical nonzero selection. -/
def actualOldOptionalHaarRoster432:Finset (Link N.val):=by
  classical
  exact Finset.univ.filter fun e=>
    actualActiveLink sites L r tree e=true∧
      ¬∃s:Seed,originalFullMandatoryNear851 sites r
        (fun _:Link N.val=>OriginalShortMandatoryKind851.regularHaarRatio)
        (actualOldDetPhysicalAnchors432 (m:=M.val) L) e s

/-- Actual coordinate radius includes all physical colors once.
The source coordinate vector is not three independent charts. -/
def actualOldOneUsedLinkRadius432(z:A.used→ℝ)(e:Link N.val):ℝ:=
  Real.sqrt (∑c:Fin 3,
    (actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
      (actualHeldCompletion A.used z A.unused) (e,c))^2)

/-- Original analytic log ratio (sign of integrand exponent).
Zero-safe outer profile. Use only true protected small-radius
chart where sinc² positive; no offcap log continuation.
The same actual outer profile applies to Taylor components. -/
def actualOldOneUsedOptionalHaarExponent432
    (outer:Link N.val→(A.used→ℝ)→ℝ)
    (e:actualOldOptionalHaarRoster432 (N:=N) (M:=M) L sites r tree)(z:A.used→ℝ):ℂ:=
  if outer e.val z=0 then 0 else
    (outer e.val z:ℂ)*(Real.log (actualOldOwnerHaarSincRatio432
      (actualOldOneUsedLinkRadius432 A z e.val)):ℂ)

theorem actualOldOneUsedHaarIntact432
    (outer:Link N.val→(A.used→ℝ)→ℝ)
    (e:actualOldOptionalHaarRoster432 (N:=N) (M:=M) L sites r tree)(z:A.used→ℝ)
    (ho:outer e.val z=1)
    (hp:0<actualOldOwnerHaarSincRatio432 (actualOldOneUsedLinkRadius432 A z e.val)):
    Complex.exp (actualOldOneUsedOptionalHaarExponent432 A L sites r tree outer e z)=
      (actualOldOwnerHaarSincRatio432 (actualOldOneUsedLinkRadius432 A z e.val):ℂ):=by
  unfold actualOldOneUsedOptionalHaarExponent432
  rw [ho]
  simp [←Complex.ofReal_exp,Real.exp_log hp]

theorem actualOldOneUsedHaarPos432(z:A.used→ℝ)(e:Link N.val)
    (h:actualOldOneUsedLinkRadius432 A z e<Real.pi):
    0<actualOldOwnerHaarSincRatio432 (actualOldOneUsedLinkRadius432 A z e):=by
  let r:=actualOldOneUsedLinkRadius432 A z e
  have hr:0≤r:=Real.sqrt_nonneg _
  change r<Real.pi at h
  change 0<actualOldOwnerHaarSincRatio432 r
  by_cases hz:r=0
  · simp [actualOldOwnerHaarSincRatio432,hz]
  · have hp:0<r:=lt_of_le_of_ne hr (Ne.symm hz)
    simp only [actualOldOwnerHaarSincRatio432,hz,if_false]
    exact sq_pos_of_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi hp h) hp)

end Step17Source.Occupied.Marked
