import TargetFreeFlux.FreeGaussianSmooth
import ChargeCalibration.FreeInput
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Exact non-lattice free-calibration roster, profile/pair difference law,
free Gaussian word read, and ordinary profile support lemmas collected
verbatim from Packet 227 (`ActualStressStencil432`, `ActualCalibrationRawRoster432`,
`ActualQReferenceLift432`, `ActualFreeSmear432`, `ActualFreeWords432`,
`ActualCalibrationBumps432`, `ActualSeparatedDiagonal432`). -/

namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Filter Topology Set
open LinearJets.RadialGaussian XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators ContDiff Matrix ENNReal
noncomputable section

def colorDotRaw (l r : Letter) : Raw :=
  ∑ a : Fin 3, word [(l, a), (r, a)]

def rawB (a b : Fin 4) : Raw := colorDotRaw (.gluino [] a) (.gluino [] b)

abbrev LowPlane := { p : Fin 4 × Fin 4 // p.1 < p.2 }

def currentTCoeff (μ α : Fin 4) (p : LowPlane) (β : Fin 4) : ℂ :=
  (if μ = p.1.1 then gammaSpin p.1.2 α β else 0) -
  (if μ = p.1.2 then gammaSpin p.1.1 α β else 0)

def currentSCoeff (μ α : Fin 4) (p : LowPlane) (β : Fin 4) : ℂ :=
  (gammaSpin p.1.1 * gammaSpin p.1.2 * gammaSpin μ) α β

def rawT (μ α : Fin 4) : Raw :=
  ∑ p : LowPlane, ∑ β : Fin 4, currentTCoeff μ α p β •
    colorDotRaw (.curv [] p.1.1 p.1.2) (.gluino [] β)

def rawS (μ α : Fin 4) : Raw :=
  ∑ p : LowPlane, ∑ β : Fin 4, currentSCoeff μ α p β •
    colorDotRaw (.curv [] p.1.1 p.1.2) (.gluino [] β)

inductive CalibrationProfile
| g | gp
| dg (μ : Fin 4)
| df (μ : Fin 4)
| df1 (μ : Fin 4)
| df2 (μ : Fin 4)

inductive CurrentKind
| S | T

def rawCurrent (k : CurrentKind) : Fin 4 → Fin 4 → Raw :=
  match k with
  | .S => rawS
  | .T => rawT

inductive CalibrationTag
| B1 | B2
| current (k : CurrentKind) (μ α : Fin 4)

def CalibrationTag.raw : CalibrationTag → Raw
| .B1 => rawB 0 1
| .B2 => rawB 2 3
| .current k μ α => rawCurrent k μ α

structure CalibrationSlot where
  tag : CalibrationTag
  profile : CalibrationProfile

def CalibrationSlot.label (s : CalibrationSlot) : Raw := s.tag.raw

abbrev CalibrationWord := List CalibrationSlot

def divergenceWord (k : CurrentKind) (μ : Fin 4) : CalibrationWord :=
  [⟨.current k μ 0, .dg μ⟩, ⟨.current .T 3 3, .gp⟩]

def zWord (μ : Fin 4) : CalibrationWord :=
  [⟨.B1, .dg μ⟩, ⟨.B2, .gp⟩]

def nestedWord (k l : CurrentKind) (ν μ : Fin 4) (second : Bool) :
    CalibrationWord :=
  [⟨.current k ν 3, if second then .df2 ν else .df1 ν⟩,
   ⟨.current l μ 0, .df μ⟩, ⟨.B1, .g⟩, ⟨.B2, .gp⟩]

def yDivergence (read : CalibrationWord → ℂ) (k : CurrentKind) : ℂ :=
  ∑ μ : Fin 4, read (divergenceWord k μ)

def yZ (read : CalibrationWord → ℂ) : ℂ :=
  -∑ μ : Fin 4, (gammaSpin μ * (-chargeSpin)) 0 3 *
    read (zWord μ)

def yNested (read : CalibrationWord → ℂ) (k l : CurrentKind) : ℂ :=
  ∑ ν : Fin 4, ∑ μ : Fin 4,
    (read (nestedWord k l ν μ false) - read (nestedWord k l ν μ true))

def rawReadings (read : CalibrationWord → ℂ) : Readings :=
  ⟨yDivergence read .S, yDivergence read .T, yZ read,
    yNested read .S .S, yNested read .S .T, yNested read .T .S, yNested read .T .T⟩

inductive ReadKind
| S | T | Z | SS | ST | TS | TT

structure ReadTemplate where
  n : ℕ
  coeff : Fin n → ℂ
  word : Fin n → CalibrationWord

def divTemplate (k : CurrentKind) : ReadTemplate :=
  ⟨4, fun _ => 1, divergenceWord k⟩

def zTemplate : ReadTemplate :=
  ⟨4, fun μ => -(gammaSpin μ * (-chargeSpin)) 0 3, zWord⟩

abbrev NestedIndex := Fin 4 × Fin 4 × Fin 2

def nestedCoeff (t : NestedIndex) : ℂ := if t.2.2 = 0 then 1 else -1
def nestedAt (k l : CurrentKind) (t : NestedIndex) : CalibrationWord :=
  nestedWord k l t.1 t.2.1 (decide (t.2.2 ≠ 0))

def nestedTemplate (k l : CurrentKind) : ReadTemplate :=
  let e := Fintype.equivFin NestedIndex
  ⟨Fintype.card NestedIndex, nestedCoeff ∘ e.symm, nestedAt k l ∘ e.symm⟩

def readTemplate : ReadKind → ReadTemplate
| .S => divTemplate .S
| .T => divTemplate .T
| .Z => zTemplate
| .SS => nestedTemplate .S .S
| .ST => nestedTemplate .S .T
| .TS => nestedTemplate .T .S
| .TT => nestedTemplate .T .T

structure ActualCalibrationProfiles where
  g : Test
  gp : Test
  f : Test
  f1 : Test
  f2 : Test
  compact : HasCompactSupport g ∧ HasCompactSupport gp ∧
    HasCompactSupport f ∧ HasCompactSupport f1 ∧ HasCompactSupport f2
  inner : ∃ U : Set E4, IsOpen U ∧ tsupport g ⊆ U ∧ ∀ x ∈ U, f2 x = 1
  middle : ∃ U : Set E4, IsOpen U ∧ tsupport f2 ⊆ U ∧ ∀ x ∈ U, f x = 1
  outer : ∃ U : Set E4, IsOpen U ∧ tsupport f ⊆ U ∧ ∀ x ∈ U, f1 x = 1

def ActualCalibrationProfiles.read (P : ActualCalibrationProfiles) (aq : ℝ) :
    CalibrationProfile → Test
  | .g => P.g
  | .gp => P.gp
  | .dg μ => (aq : ℂ) • profile [μ] P.g
  | .df μ => (aq : ℂ) • profile [μ] P.f
  | .df1 μ => (aq : ℂ) • profile [μ] P.f1
  | .df2 μ => (aq : ℂ) • profile [μ] P.f2

theorem ordinary_profile_apply (μ : Fin 4) (g : Test) (x : E4) :
    profile [μ] g x = fderiv ℝ (g : E4 → ℂ) x (EuclideanSpace.single (μ + 1) 1) := by
  simp [profile, LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]

theorem ordinary_profile_support (μ : Fin 4) (g : Test) :
    tsupport (profile [μ] g) ⊆ tsupport g := by
  have h : (profile [μ] g : E4 → ℂ) =
      fun x => fderiv ℝ (g : E4 → ℂ) x (EuclideanSpace.single (μ + 1) 1) :=
    funext (ordinary_profile_apply μ g)
  rw [h]
  exact tsupport_fderiv_apply_subset ℝ _

theorem all_profile_support (D : List (Fin 4)) (f : Test) :
    tsupport (profile D f) ⊆ tsupport f := by
  induction D with
  | nil => exact Subset.rfl
  | cons μ D ih =>
    change tsupport (profile [μ] (profile D f)) ⊆ tsupport f
    exact (ordinary_profile_support μ (profile D f)).trans ih

theorem profile_zero_outside (D : List (Fin 4)) (f : Test) (x : E4)
    (hx : x ∉ tsupport f) : profile D f x = 0 := by
  by_contra h
  exact hx (all_profile_support D f (subset_closure h))

structure ActualFreePair where
  g : Test
  gp : Test
  compact : HasCompactSupport g ∧ HasCompactSupport gp
  real_g : ∀ x, (g x).im = 0
  real_gp : ∀ x, (gp x).im = 0
  nonneg_g : ∀ x, 0 ≤ (g x).re
  nonneg_gp : ∀ x, 0 ≤ (gp x).re
  mass_g : (∫ x, (g x).re) = 1
  mass_gp : (∫ x, (gp x).re) = 1
  gap : ℝ
  radius : ℝ
  gap_pos : 0 < gap
  radius_pos : 0 < radius
  bounds : ∀ x ∈ tsupport g, ∀ y ∈ tsupport gp,
    gap ≤ (x-y) 0 ∧ ‖x-y‖ ≤ radius

def bumpLaw (g : Test) : Measure E4 :=
  volume.withDensity (fun x => ENNReal.ofReal (g x).re)

theorem bumpLaw_univ (g : Test) (hg : ∀ x, 0 ≤ (g x).re)
    (hm : (∫ x, (g x).re) = 1) : bumpLaw g univ = 1 := by
  have hre : Integrable (fun x : E4 => (g x).re) := g.integrable.re
  rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hre (Eventually.of_forall hg), hm,
    ENNReal.ofReal_one]

theorem bumpLawFinite (g : Test) (hg : ∀ x, 0 ≤ (g x).re)
    (hm : (∫ x, (g x).re) = 1) : IsFiniteMeasure (bumpLaw g) :=
  ⟨by rw [bumpLaw_univ g hg hm]; exact ENNReal.one_lt_top⟩

theorem bumpLaw_support (g : Test) : ∀ᵐ x ∂bumpLaw g, x ∈ tsupport g := by
  rw [bumpLaw,ae_withDensity_iff (by fun_prop)]
  filter_upwards [] with x hx
  have hne : g x ≠ 0 := by
    intro hz
    apply hx
    simp [hz]
  exact subset_closure hne

def diffMap (xy : E4 × E4) : E4 := xy.1-xy.2

theorem diffMap_measurable : Measurable diffMap := by
  unfold diffMap
  fun_prop

def differenceLaw (g gp : Test) : Measure E4 :=
  ((bumpLaw g).prod (bumpLaw gp)).map diffMap

theorem differenceLaw_univ (p : ActualFreePair) : differenceLaw p.g p.gp univ = 1 := by
  letI := bumpLawFinite p.g p.nonneg_g p.mass_g
  letI := bumpLawFinite p.gp p.nonneg_gp p.mass_gp
  rw [differenceLaw,Measure.map_apply diffMap_measurable MeasurableSet.univ,preimage_univ,
    ← univ_prod_univ,Measure.prod_prod,bumpLaw_univ p.g p.nonneg_g p.mass_g,
    bumpLaw_univ p.gp p.nonneg_gp p.mass_gp,one_mul]

theorem differenceLaw_bounds (p : ActualFreePair) :
    ∀ᵐ x ∂differenceLaw p.g p.gp, p.gap ≤ x 0 ∧ ‖x‖ ≤ p.radius := by
  letI := bumpLawFinite p.g p.nonneg_g p.mass_g
  letI := bumpLawFinite p.gp p.nonneg_gp p.mass_gp
  have hmset : MeasurableSet {x : E4 | p.gap ≤ x 0 ∧ ‖x‖ ≤ p.radius} :=
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
      |>.inter (isClosed_le continuous_norm continuous_const)).measurableSet
  have hmset' : MeasurableSet {z : E4 × E4 | p.gap ≤ (diffMap z) 0 ∧ ‖diffMap z‖ ≤ p.radius} :=
    hmset.preimage diffMap_measurable
  rw [differenceLaw, ae_map_iff diffMap_measurable.aemeasurable hmset]
  rw [Measure.ae_prod_iff_ae_ae hmset']
  filter_upwards [bumpLaw_support p.g] with x hx
  filter_upwards [bumpLaw_support p.gp] with y hy
  exact p.bounds x hx y hy

/-- The collaborator's abstract Separation is now the actual
difference measure of the literal two base profiles. -/
def ActualFreePair.separation (p : ActualFreePair) : Separation where
  law := differenceLaw p.g p.gp
  finite := ⟨by rw [differenceLaw_univ p]; exact ENNReal.one_lt_top⟩
  mass := by
    intro hz
    have h := differenceLaw_univ p
    rw [hz] at h
    simp at h
  gap := p.gap
  radius := p.radius
  hg := p.gap_pos
  hr := p.radius_pos
  bounds := differenceLaw_bounds p

/-- Actual product smear identity with the exact density weights.
The kernel is evaluated at x-y, not separately normalized. -/
theorem differenceLaw_integral (p : ActualFreePair) (K : E4 → ℂ)
    (hK : Measurable K) (hi : Integrable K p.separation.law) :
    ∫ z, K z ∂p.separation.law =
      ∫ x : E4, (p.g x).re • ∫ y : E4, (p.gp y).re • K (x-y) := by
  letI := bumpLawFinite p.g p.nonneg_g p.mass_g
  letI := bumpLawFinite p.gp p.nonneg_gp p.mass_gp
  have hp : Integrable (fun xy : E4 × E4 => K (diffMap xy))
      ((bumpLaw p.g).prod (bumpLaw p.gp)) :=
    hi.comp_aemeasurable diffMap_measurable.aemeasurable
  change ∫ z, K z ∂differenceLaw p.g p.gp = _
  rw [differenceLaw,integral_map diffMap_measurable.aemeasurable hK.aestronglyMeasurable,
    integral_prod _ hp]
  have hread (g : Test) (hg : ∀ x, 0 ≤ (g x).re) (f : E4 → ℂ) :
      (∫ x, f x ∂bumpLaw g) = ∫ x, (g x).re • f x := by
    rw [bumpLaw,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (hg x)]
  rw [hread p.g p.nonneg_g]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hread p.gp p.nonneg_gp]
  rfl



def freeWordPoint (w : CalibrationWord) (x : Fin w.length → E4) : ℂ :=
  pointRaw x (fun i => (w.get i).label)

theorem freeWordPoint_smooth (w : CalibrationWord) :
    ContDiffOn ℝ ∞ (freeWordPoint w) {x | Function.Injective x} := by
  classical
  unfold freeWordPoint pointRaw rawMoment
  apply ContDiffOn.sum
  intro v _
  apply contDiffOn_const.mul
  exact (wickWord_smooth v).comp
    ((contDiff_pi.mpr fun i => oldCoords_smooth.comp (contDiff_apply ℝ E4 i)).contDiffOn)
    (fun x hx i j e => hx (oldCoords_injective e))

def wordCompact (profiles : CalibrationProfile → Test) (w : CalibrationWord) :
    Set (Fin w.length → E4) := Set.pi univ (fun i => tsupport (profiles (w.get i).profile))

theorem wordCompact_isCompact (profiles : CalibrationProfile → Test)
    (hc : ∀ p, HasCompactSupport (profiles p)) (w : CalibrationWord) :
    IsCompact (wordCompact profiles w) :=
  isCompact_univ_pi fun _ => hc _

theorem wordCompact_disjoined (profiles : CalibrationProfile → Test) (w : CalibrationWord)
    (h : w.Pairwise (fun p s => Disjoint (tsupport (profiles p.profile))
      (tsupport (profiles s.profile)))) :
    wordCompact profiles w ⊆ {x | Function.Injective x} := by
  intro x hx i j he
  rcases lt_trichotomy i j with hij|rfl|hji
  · have hz := Set.disjoint_left.mp (h.rel_get_of_lt hij)
    exact False.elim (hz (hx i (mem_univ i)) (he.symm ▸ hx j (mem_univ j)))
  · rfl
  · have hz := Set.disjoint_left.mp (h.rel_get_of_lt hji)
    exact False.elim (hz (hx j (mem_univ j)) (he ▸ hx i (mem_univ i)))

def freeWordIntegrand (profiles : CalibrationProfile → Test) (w : CalibrationWord)
    (x : Fin w.length → E4) : ℂ :=
  (∏ i, profiles (w.get i).profile (x i)) * freeWordPoint w x

theorem freeWordIntegrand_support (profiles : CalibrationProfile → Test)
    (w : CalibrationWord) :
    Function.support (freeWordIntegrand profiles w) ⊆ wordCompact profiles w := by
  intro x hx i _
  by_contra hn
  have hzero : profiles (w.get i).profile (x i) = 0 := by
    by_contra hz
    exact hn (subset_closure hz)
  have hp : (∏ j, profiles (w.get j).profile (x j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  apply hx
  show freeWordIntegrand profiles w x = 0
  rw [freeWordIntegrand, hp, zero_mul]

theorem freeWord_integrable (profiles : CalibrationProfile → Test) (w : CalibrationWord)
    (hc : ∀ p, HasCompactSupport (profiles p))
    (hs : w.Pairwise (fun p s => Disjoint (tsupport (profiles p.profile))
      (tsupport (profiles s.profile)))) :
    Integrable (freeWordIntegrand profiles w) := by
  have hp : Continuous (fun x : Fin w.length → E4 =>
      ∏ i, profiles (w.get i).profile (x i)) :=
    continuous_finsetProd _ fun i _ => (profiles (w.get i).profile).continuous.comp (continuous_apply i)
  have hf : ContinuousOn (freeWordIntegrand profiles w) (wordCompact profiles w) :=
    hp.continuousOn.mul ((freeWordPoint_smooth w).continuousOn.mono (wordCompact_disjoined profiles w hs))
  exact (integrableOn_iff_integrable_of_support_subset (freeWordIntegrand_support profiles w)).mp
    (hf.integrableOn_compact (wordCompact_isCompact profiles hc w))

/-- Literal free reference word, including the normal Wick statistic
and actual compact derivative insertions in their original label order. -/
def freeWordRead (profiles : CalibrationProfile → Test) (w : CalibrationWord) : ℂ :=
  ∫ x : Fin w.length → E4, freeWordIntegrand profiles w x

structure ActualFreeCalibration where
  base : ActualCalibrationProfiles
  pair : ActualFreePair
  pair_g : pair.g = base.g
  pair_gp : pair.gp = base.gp
  compact : ∀ p, HasCompactSupport (base.read 1 p)
  separated : ∀ r (j : Fin (readTemplate r).n),
    ((readTemplate r).word j).Pairwise fun s t =>
      Disjoint (tsupport (base.read 1 s.profile)) (tsupport (base.read 1 t.profile))

def ActualFreeCalibration.readings (F : ActualFreeCalibration) : Readings :=
  rawReadings (freeWordRead (F.base.read 1))

/-- Mixed free values are the actual finite Gaussian integrals, not
free fit parameters. Only four exact original free identities remain:
divS=0, explicit divT, explicit scalar derivative Z, and SS=c0 Z. -/
def ActualFreeCalibration.reference (F : ActualFreeCalibration) : Free :=
  ChargeCalibration.reference F.pair.separation F.readings.ST F.readings.TS F.readings.TT

structure LiteralFreeFluxRows (F : ActualFreeCalibration) : Prop where
  S : F.readings.S = 0
  T : F.readings.T = F.reference.T
  Z : F.readings.Z = F.reference.Z
  SS : F.readings.SS = F.reference.lead

theorem freeValues_of_literal_rows (F : ActualFreeCalibration)
    (H : LiteralFreeFluxRows F) : F.readings = freeValues F.reference := by
  rcases H with ⟨hS,hT,hZ,hSS⟩
  cases hv : F.readings
  simp_all [freeValues,ActualFreeCalibration.reference,ChargeCalibration.reference]



end
end ChargeCalibration
