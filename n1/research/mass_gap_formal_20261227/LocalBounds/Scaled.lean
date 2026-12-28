import LocalBounds.Prefix
import LocalBounds.ComplexTests

/-!
# The same scaled local field realizes both vacuum legs and the full column

Keep a finite left cut through the compact-test identity, with the
Jacobian in four real dimensions. Remove the left cut strongly only
after identifying the two real smears in the physical representation.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum (Motion Represents hookTests Ops)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

local notation "Test" => SchwartzMap Momentum ℂ

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {ν : Measure X} {S : Model H ν}
    {E b : ℝ} {D : ℝ → Op H} {K : ℝ} {p : ℕ} {U : Submodule ℂ H}

private def partSum (z : ℂ) (x : ℂ) : ℂ := (x.re:ℂ) + z * x.im

private theorem scale_integral (hE : 0 < E) (f g : Test) (z : ℂ)
    (hg : ∀ x, partSum z (g x) = Complex.ofReal ((E^5)⁻¹ * E^4) * f (E • x))
    (W : Spacetime → Op H) :
    (∫ x, f x • ((↑((E^5)⁻¹) : ℂ) • W (param E x))) =
    ∫ y, partSum z (g (coordinates.symm y)) • W y := by
  rw [← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).integral_comp'
    (fun y => partSum z (g (coordinates.symm y)) • W y)]
  let F := fun x => f x • ((↑((E^5)⁻¹) : ℂ) • W (param E x))
  have step (x : Momentum) : partSum z (g (coordinates.symm (coordinates x))) • W (coordinates x) =
      E^4 • F (E • x) := by
    rw [ContinuousLinearEquiv.symm_apply_apply,hg]
    simp only [F,param,inv_smul_smul₀ hE.ne',← Complex.coe_smul (E^4),
      Complex.ofReal_mul,smul_smul]
    congr 1
    ring
  change (∫ x, F x) = ∫ x, partSum z (g (coordinates.symm (coordinates x))) • W (coordinates x)
  simp_rw [step]
  rw [integral_smul,Measure.integral_comp_smul,finrank_euclideanSpace_fin,
    abs_of_pos (by positivity : 0 < (E^4)⁻¹),smul_smul,mul_inv_cancel₀ (by positivity : E^4 ≠ 0),one_smul]

variable [CompleteSpace H] {s : Continuum.Sector U} {m : Motion s}
    {A : Hook.S → Ops U} (B : Boosts S)

private theorem complex_post (rep : Represents m hookTests A D) (hE : 0 < E) (heb : E ≤ b)
    (g : Test) (hg : HasCompactSupport (⇑g)) (z : ℂ) :
    (∫ y, partSum z (g (coordinates.symm y)) • m.sliceOrbit (s.P b) (s.P E) (D b) b y) =
      s.P b * s.right hE.le (A (testPart Complex.reCLM g) + z • A (testPart Complex.imCLM g)) := by
  let W := m.sliceOrbit (s.P b) (s.P E) (D b) b
  have cont : Continuous W :=
    ((continuous_const.mul (m.tr b).diffL.continuous).mul continuous_const).mul
      ((m.tr b).diffR.continuous.mul continuous_const)
  let T (ℓ : ℂ →L[ℝ] ℝ) (y : Spacetime) := ((testPart ℓ g).val y : ℂ) • W y
  have hi (ℓ : ℂ →L[ℝ] ℝ) : Integrable (T ℓ) := by
    have q : Continuous (testPart ℓ g).val := (hookTests.smooth (testPart ℓ g)).continuous
    have h : HasCompactSupport (testPart ℓ g).val := part_compact ℓ hg
    exact ((Complex.continuous_ofReal.comp q).smul cont).integrable_of_hasCompactSupport
      (h.comp_left Complex.ofReal_zero).smul_right
  have cut : s.P b * s.P b = s.P b := ContinuousLinearMap.ext (s.cut.idem _ (hE.le.trans heb))
  have hp (ℓ : ℂ →L[ℝ] ℝ) : (∫ y, T ℓ y) = s.P b * s.right hE.le (A (testPart ℓ g)) :=
    (rep.physical hE heb _ cut (part_compact ℓ hg)).1
  have h (y : Spacetime) : partSum z (g (coordinates.symm y)) • W y =
      T Complex.reCLM y + z • T Complex.imCLM y := by
    rw [partSum,add_smul,mul_smul]
    rfl
  change (∫ y, partSum z (g (coordinates.symm y)) • W y) = _
  simp_rw [h]
  have hz : Integrable (fun y => z • T Complex.imCLM y) := by
    have k := hi Complex.imCLM
    refine Integrable.mono' (k.norm.const_mul ‖z‖)
      (aestronglyMeasurable_const.smul k.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y => (norm_smul z (T Complex.imCLM y)).le
  rw [integral_add (hi _) hz,integral_smul,hp,hp,← mul_smul_comm,← mul_add]
  rfl

variable (agree : ∀ t, 0 < t → m.tr t = B.tr t) (cut : ∀ t, 0 < t → s.P t = S.P t)
  (rep : Represents m hookTests A D)
  (nest : ∀ a b, 0 < a → a ≤ b → D a = S.P a * D b * S.P a)
  (hk : 0 ≤ K) (poly : ∀ b, 0 < b → ‖D b‖ ≤ K * (1+b)^p)

include agree cut rep nest in
private theorem read_prefix (hE : 0 < E) (heb : E ≤ b) (f g : Test) (z : ℂ)
    (scale : ∀ x, partSum z (g x) = Complex.ofReal ((E^5)⁻¹ * E^4) * f (E • x))
    (hg : HasCompactSupport (⇑g)) :
    prefixOp B D E b f =
      s.P b * s.right hE.le (A (testPart Complex.reCLM g) + z • A (testPart Complex.imCLM g)) := by
  let W := m.sliceOrbit (s.P b) (s.P E) (D b) b
  refine Eq.trans ?_ ((scale_integral hE f g z scale W).trans (complex_post rep hE heb g hg z))
  apply integral_congr_ae
  filter_upwards with x
  have hb := hE.trans_le heb
  have h := prefix_nested B nest hE heb le_rfl x
  rw [← h]
  simp only [W,Motion.sliceOrbit,agree _ hb,cut _ hb,cut _ hE,right_full B heb,
    prefixOrbit,mul_smul_comm,smul_mul_assoc,mul_assoc]

include agree cut rep nest in
private theorem read_full (hE : 0 < E) (f g : Test) (z : ℂ)
    (scale : ∀ x, partSum z (g x) = Complex.ofReal ((E^5)⁻¹ * E^4) * f (E • x))
    (hg : HasCompactSupport (⇑g)) :
    fullColumn B hk poly E f =
      s.right hE.le (A (testPart Complex.reCLM g) + z • A (testPart Complex.imCLM g)) := by
  let L := s.right hE.le (A (testPart Complex.reCLM g) + z • A (testPart Complex.imCLM g))
  ext v
  have h := ((ContinuousLinearMap.apply ℂ H v).continuous.tendsto _).comp
    (prefix_limit B nest hk poly hE f)
  refine tendsto_nhds_unique h ?_
  have t := S.exhaust (monotone_nat_of_le_succ (roof_next hE)) (roof_top hE) (L v)
  refine t.congr' (Eventually.of_forall fun j => ?_)
  change S.P (roof E j) (L v) = prefixOp B D E (roof E j) f v
  rw [read_prefix B agree cut rep nest hE (roof_low hE j) f g z scale hg,
    cut _ (hE.trans_le (roof_low hE j))]
  rfl

include agree cut rep nest in
theorem Compose.scaled_read {G : Module.End ℂ U} (r : EnergyCut G s.P) :
    ScaledRead r s.Ω (fullColumn B hk poly) (fullColumn B hk poly)
      (fun g => (complexField A g).act) (fun g => (complexField A g).dagger.act) := by
  filter_upwards with E hE f h g hc scale hg
  constructor
  · have hs (x : Momentum) :
        partSum Complex.I (g x) = Complex.ofReal ((E^5)⁻¹ * E^4) * f (E • x) := by
      rw [← scale,partSum,mul_comm,Complex.re_add_im]
    rw [read_full B agree cut rep nest hk poly hE f g _ hs hg]
    exact fun _ => rfl
  · have hs (x : Momentum) :
        partSum (-Complex.I) (g x) = Complex.ofReal ((E^5)⁻¹ * E^4) * h (E • x) := by
      have t := congrArg (fun w : ℂ => conj w) (scale x)
      simp only [map_mul,Complex.conj_ofReal] at t
      rw [hc,← t,partSum]
      apply Complex.ext <;> simp
    rw [read_full B agree cut rep nest hk poly hE h g _ hs hg,complex_dagger rep hg,
      neg_smul Complex.I (A (testPart Complex.imCLM g)),← sub_eq_add_neg]
    let Y := A (testPart Complex.reCLM g) - Complex.I • A (testPart Complex.imCLM g)
    change (Y.act (s.cut.core hE.le s.Ω) : H) = (Y.act s.Ω : H)
    rw [show s.cut.core hE.le s.Ω = s.Ω from Subtype.ext (s.fix hE.le)]

#print axioms XuGap.Compose.scaled_read
end XuGap
