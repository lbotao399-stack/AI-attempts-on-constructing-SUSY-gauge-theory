import WeylMaximum.Sharp

/-! The odd inverse differs from the reciprocal of a positive singular value by at most that singular value. Both vanish at zero under the total inverse convention. -/
namespace XuGap.WeylTail
noncomputable section
open scoped BigOperators

section
open MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open WeylMaximum (least)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 < t)
local notation "law" => linkMeasure n
local notation "s" => Real.sqrt (WeylMaximum.least U)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => ModeProduct.density β U 0
local notation "M" => WeylMaximum.density β U (fun _ => t)

theorem scalar {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) :
    Real.sqrt (TwoCofactor.ratio x) ≤ (Real.sqrt x)⁻¹ ∧
    (Real.sqrt x)⁻¹ ≤ Real.sqrt (TwoCofactor.ratio x) + Real.sqrt x := by
  rw [TwoCofactor.ratio,Real.sqrt_mul (inv_nonneg.mpr p),Real.sqrt_inv]
  have y : Real.sqrt (1-x) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1-x ≤ 1 by linarith)
  refine ⟨mul_le_of_le_one_right (by positivity) y,?_⟩
  rcases p.eq_or_lt with e|e
  · simp [← e]
  have h : 1-x ≤ Real.sqrt (1-x) := by
    have v := Real.sq_sqrt (sub_nonneg.mpr q)
    nlinarith [Real.sqrt_nonneg (1-x)]
  have u := Real.sqrt_pos.mpr e
  apply le_of_mul_le_mul_left _ u
  rw [mul_inv_cancel₀ u.ne',mul_add,← mul_assoc,mul_inv_cancel₀ u.ne',one_mul,
    ← pow_two,Real.sq_sqrt p]
  linarith

def inverse := if s ≤ t then G / s else 0

theorem nonnegative : 0 ≤ inverse β U t := by
  unfold inverse
  split
  · exact div_nonneg (ModeProduct.nonnegative_density _ _ _) (Real.sqrt_nonneg _)
  exact le_rfl

theorem measurable : Measurable (fun A : Config n => inverse β A t) := by
  have h := Real.continuous_sqrt.measurable.comp (WeylMaximum.measurable (n:=n))
  exact Measurable.ite (measurableSet_le h measurable_const)
    ((ModeProduct.borel β 0).div h) measurable_const

theorem compare :
    M ≤ inverse β U t ∧ inverse β U t ≤ M + G * s := by
  simp only [WeylMaximum.density,min_self,inverse,div_eq_mul_inv]
  split
  · obtain ⟨p,q⟩ := scalar (WeylMaximum.interval U).1 (WeylMaximum.interval U).2
    rw [← mul_add]
    exact ⟨mul_le_mul_of_nonneg_left p (ModeProduct.nonnegative_density _ _ _),
      mul_le_mul_of_nonneg_left q (ModeProduct.nonnegative_density _ _ _)⟩
  rw [zero_add]
  exact ⟨le_rfl,mul_nonneg (ModeProduct.nonnegative_density _ _ _) (Real.sqrt_nonneg _)⟩

theorem bound : inverse β U t ≤ M + G := by
  refine (compare β U t).2.trans (add_le_add_right ?_ _)
  exact mul_le_of_le_one_right (ModeProduct.nonnegative_density _ _ _)
    (by simpa using Real.sqrt_le_sqrt (WeylMaximum.interval U).2)

include lo even in
theorem integrable : Integrable (fun A : Config n => inverse β A t) law := by
  refine ((WeylMaximum.integrable β lo even (fun _ => t)).add (ModeProduct.integrable β 0)).mono'
    (measurable β t).aestronglyMeasurable (Eventually.of_forall fun A => ?_)
  rw [Real.norm_of_nonneg (nonnegative β A t)]
  exact bound β A t

end

/-! The normalized inverse moment controls both physical maxima with additive error bounded by the lattice spacing, uniformly in the threshold, volume and coupling. -/
section
open MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open WeylMaximum (least)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 < t)
local notation "law" => linkMeasure n
local notation "s" => Real.sqrt (WeylMaximum.least U)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => ModeProduct.density β U 0
local notation "M" => WeylMaximum.density β U (fun _ => t)
local notation "Y" => WeylMaximum.density β
local notation "T" => fun (_ : Fin 2) => t

def moment := a * (∫ A : Config n, inverse β A t ∂law) / Z

def optimum := a * (∫ A : Config n, WeylMaximum.density β A T ∂law) / Z

include lo even ha

theorem positive : 0 ≤ optimum (n:=n) β a t := by
  exact div_nonneg (mul_nonneg ha.le (integral_nonneg fun _ => WeylMaximum.nonnegative _ _ _))
    (BareBound.zero_mass β lo even).le

theorem difference :
    optimum (n:=n) β a t ≤ moment (n:=n) β a t ∧
    moment (n:=n) β a t ≤ optimum (n:=n) β a t + a := by
  have d := BareBound.zero_mass (n:=n) β lo even
  have z := WeylMaximum.integrable β lo even T
  have g := ModeProduct.integrable (n:=n) β 0
  have y := integrable β lo even t
  constructor
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (integral_mono z y (fun U => (compare β U t).1)) ha.le) d.le
  have h := integral_mono y (z.add g) (fun U => bound β U t)
  have p := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h ha.le) d.le
  simp only [Pi.add_apply] at p
  rw [integral_add z g,ModeProduct.partition β lo even,mul_add,add_div,
    mul_div_cancel_right₀ _ d.ne'] at p
  exact p

include hβ

theorem attained :
    ∃ F, MeasurableMaximum.tests a (WeylMaximum.project T) F ∧
    WeylMaximum.absolute β F a Set.univ = optimum (n:=n) β a t ∧
    actualU1SourceFunctional _ (MeasurableMaximum.request β lo even a ha hβ F) =
      ((optimum (n:=n) β a t : ℝ) : ℂ) := by
  obtain ⟨F,p,h⟩ := WeylMaximum.simultaneous β lo even T a ha hβ
  have m := h Set.univ
  rw [Measure.restrict_univ,MeasurableMaximum.signed,Measure.restrict_univ] at m
  exact ⟨F,p,m⟩

theorem estimate (F : Config n → Fin 2 → Slot n → ℂ)
    (p : MeasurableMaximum.tests a (WeylMaximum.project T) F) :
    ‖actualU1SourceFunctional _ (MeasurableMaximum.request β lo even a ha hβ F)‖ ≤
      WeylMaximum.absolute β F a Set.univ ∧
    WeylMaximum.absolute β F a Set.univ ≤ optimum (n:=n) β a t := by
  have h := WeylMaximum.sandwich β lo even T F a ha hβ Set.univ p
  have u := MeasurableMaximum.compare β lo even Set.univ (MeasurableMaximum.integrand β a F)
  rw [Measure.restrict_univ] at h
  rw [Measure.restrict_univ] at u
  exact ⟨u.trans (by simpa only [MeasurableMaximum.variation,Measure.restrict_univ] using h.1),h.2⟩

end

/-! Along any actual sequence of regulators the reciprocal criterion is necessary and sufficient for decay for all allowed link-dependent opposite Weyl pairs, even with absolute height resolution. -/
section
open ActualFiniteSU2OverlapU01 MeasureTheory Filter Topology
variable (q : ActualU1FiniteStages) (t : ℕ → ℝ)
    (a : Tendsto (fun i => (q i).spacing) atTop (𝓝 0))
local notation "T" => fun i => fun (_ : Fin 2) => t i
local notation "P" => fun i => WeylMaximum.project (n:=Geometry.n (FixedRegulator.geometry (q i))) (T i)
local notation "A" => fun (i : ℕ) => FixedRegulator.spacing (q i)
local notation "B" => fun (i : ℕ) => FixedRegulator.beta (q i)
local notation "N" => fun (i : ℕ) => Geometry.n (FixedRegulator.geometry (q i))
local notation "V" => fun (i : ℕ) => optimum (n:=N i) (B i) (A i) (t i)
local notation "M" => fun (i : ℕ) => moment (n:=N i) (B i) (A i) (t i)

def signed := ∀ F : (∀ i, (q i).gaugeConfig → Fin 2 → (q i).slots → ℂ), (∀ i, MeasurableMaximum.tests (A i) (P i) (F i)) →
  Tendsto (fun i => ‖actualU1CutoffSource q i
    ⟨2,fun U j => smearedGluinoRow (A i) (F i U j)⟩‖) atTop (𝓝 0)

def resolved := ∀ F : (∀ i, (q i).gaugeConfig → Fin 2 → (q i).slots → ℂ), (∀ i, MeasurableMaximum.tests (A i) (P i) (F i)) →
  Tendsto (fun i => WeylMaximum.absolute (B i) (F i) (A i) Set.univ) atTop (𝓝 0)

theorem implication (p : resolved q t) : signed q t := by
  intro F b
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) (p F b)
  exact (estimate (q i).beta (q i).geometry.lower (q i).geometry.even (q i).spacing
    (q i).spacing_pos (q i).beta_nonneg (t i) (F i) (b i)).1

theorem tests (p : Tendsto V atTop (𝓝 0)) : resolved q t := by
  intro F b
  have h (i : ℕ) := estimate (q i).beta (q i).geometry.lower (q i).geometry.even (q i).spacing
    (q i).spacing_pos (q i).beta_nonneg (t i) (F i) (b i)
  exact squeeze_zero (fun i => (norm_nonneg _).trans (h i).1) (fun i => (h i).2) p

theorem recover (p : signed q t) : Tendsto V atTop (𝓝 0) := by
  choose F b h using fun i => attained (q i).beta (q i).geometry.lower (q i).geometry.even
    (q i).spacing (q i).spacing_pos (q i).beta_nonneg (t i)
  refine (p F b).congr' (Eventually.of_forall fun i => ?_)
  have y := congrArg norm (h i).2
  rw [Complex.norm_of_nonneg (positive (q i).beta (q i).geometry.lower (q i).geometry.even
    (q i).spacing (q i).spacing_pos (t i))] at y
  exact y

theorem equivalent : signed q t ↔ resolved q t :=
  ⟨fun p => tests q t (recover q t p),implication q t⟩

include a in
theorem criterion : signed q t ↔ Tendsto M atTop (𝓝 0) := by
  have h (i : ℕ) := difference (q i).beta (q i).geometry.lower (q i).geometry.even
    (q i).spacing (q i).spacing_pos (t i)
  have e (i : ℕ) := positive (q i).beta (q i).geometry.lower (q i).geometry.even
    (q i).spacing (q i).spacing_pos (t i)
  constructor
  · intro y
    have w := (recover q t y).add a
    rw [zero_add] at w
    exact squeeze_zero (fun i => (e i).trans (h i).1) (fun i => (h i).2) w
  intro y
  exact implication q t (tests q t (squeeze_zero e (fun i => (h i).1) y))

end

end
end XuGap.WeylTail
#print axioms XuGap.WeylTail.scalar
#print axioms XuGap.WeylTail.inverse
#print axioms XuGap.WeylTail.nonnegative
#print axioms XuGap.WeylTail.measurable
#print axioms XuGap.WeylTail.compare
#print axioms XuGap.WeylTail.bound
#print axioms XuGap.WeylTail.integrable
#print axioms XuGap.WeylTail.moment
#print axioms XuGap.WeylTail.optimum
#print axioms XuGap.WeylTail.positive
#print axioms XuGap.WeylTail.difference
#print axioms XuGap.WeylTail.attained
#print axioms XuGap.WeylTail.estimate
#print axioms XuGap.WeylTail.signed
#print axioms XuGap.WeylTail.resolved
#print axioms XuGap.WeylTail.implication
#print axioms XuGap.WeylTail.tests
#print axioms XuGap.WeylTail.recover
#print axioms XuGap.WeylTail.equivalent
#print axioms XuGap.WeylTail.criterion
