import CappedModes.Ratios

/-! The capped density lies between the actual massless vacuum weight and the gauge density. The threshold probability uses that same capped weight. -/
namespace XuGap.CappedModes
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GaugeMass MeasureTheory Filter
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (r : ℝ) (hr : 0 < r) (u : r ≤ 1) (k : ℕ)
local notation "D" => overlap U
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local instance (k : ℕ) : MeasurableSpace (Op k) := borel _
local instance (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩
local instance (k : ℕ) : SecondCountableTopology (Op k) :=
  inferInstanceAs (SecondCountableTopology (Slot k → Slot k → ℂ))
local instance (k : ℕ) : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Op k) :=
  inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Slot k → Slot k → ℂ))


def density := gaugeDensity β U * envelope D r k

def total := ∫ A : Config n, density β A r k ∂law

def gap (n : ℕ) [NeZero n] (x : ℝ) := {A : Config n | clear (overlap A) x}

def mass (θ : ℝ) := ∫ A in gap n (θ*r), density β A r k ∂law

def fraction (θ : ℝ) := mass (n:=n) β r k θ / total (n:=n) β r k

theorem borel : Measurable (fun A : Config n => density β A r k) :=
  (ActualU1GaugeContinuityU01.gaugeDensity_continuous β).measurable.mul
    ((measurable (ι:=Slot n) r k).comp MassPair.overlap_borel)

theorem gap_measurable (x : ℝ) (p : 0 < x) : MeasurableSet (gap n x) :=
  MassPair.overlap_borel (measurable_clear (ι:=Slot n) x p)

theorem density_nonneg : 0 ≤ density β U r k :=
  mul_nonneg (gauge_density_nonnegative β U) (nonnegative _ _ _)

theorem base : ModeProduct.density β U 0 ≤ density β U r k :=
  mul_le_mul_of_nonneg_left (vacuum _ _ _) (gauge_density_nonnegative β U)

include hr u
theorem integrable : Integrable (fun A : Config n => density β A r k) law := by
  refine (BareBound.gauge_integrable β).mono' (borel β r k).aestronglyMeasurable
    (Eventually.of_forall (fun A => ?_))
  rw [Real.norm_of_nonneg (density_nonneg β A r k)]
  exact (mul_le_of_le_one_right (gauge_density_nonnegative β A)
    (bound _ r hr k (ModeProduct.dirac A) u)).trans (le_abs_self _)

include lo even
theorem lower : Z ≤ total (n:=n) β r k := by
  rw [← ModeProduct.partition β lo even]
  exact integral_mono (ModeProduct.integrable _ _) (integrable β r hr u k)
    (fun A => base β A r k)

theorem positive : 0 < total (n:=n) β r k :=
  (BareBound.zero_mass β lo even).trans_le (lower β lo even r hr u k)

end

/-! Two sides of the original-to-capped partition ratio from a single measurable lower threshold on the smallest singular value. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GaugeMass MeasureTheory Filter
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (r : ℝ) (hr : 0 < r) (u : r ≤ 1) (k : ℕ)
local notation "D" => overlap U
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
variable (θ : ℝ) (hθ : 0 < θ) (w : θ ≤ 1)
local notation "M" => total (n:=n) β r k
local notation "G" => mass (n:=n) β r k θ
local notation "P" => fraction (n:=n) β r k θ
local notation "V" => fun A : Config n => ModeProduct.density β A 0
local notation "Q" => fun A : Config n => density β A r k
local notation "E" => gap n (θ*r)

include lo even hr u

theorem probability : P ∈ Set.Icc (0:ℝ) 1 := by
  have p := positive β lo even r hr u k
  have q (A : Config n) := density_nonneg β A r k
  exact ⟨div_nonneg (integral_nonneg q) p.le,
    (div_le_one p).mpr (setIntegral_le_integral (integrable β r hr u k) (Eventually.of_forall q))⟩

include hθ w

theorem floor : P * θ^k ≤ Z / M := by
  have h := gap_measurable (n:=n) _ (mul_pos hθ hr)
  rw [fraction,div_mul_eq_mul_div,mass,← integral_indicator h,← integral_mul_const,
    ← ModeProduct.partition β lo even]
  refine div_le_div_of_nonneg_right ?_ (positive β lo even r hr u k).le
  refine integral_mono (((integrable β r hr u k).indicator h).mul_const _)
    (ModeProduct.integrable β 0) (fun A => ?_)
  by_cases y : A ∈ E
  · rw [Set.indicator_of_mem y]
    change density β A r k * θ^k ≤ ModeProduct.density β A 0
    rw [density,mul_assoc,ModeProduct.density]
    exact mul_le_mul_of_nonneg_left (good _ r hr k θ hθ w y)
      (gauge_density_nonnegative β A)
  rw [Set.indicator_of_notMem y,zero_mul]
  exact ModeProduct.nonnegative_density β A 0

omit w in
theorem ceiling (hk : 1 ≤ k) : Z / M ≤ θ + P * (1-θ) := by
  have h := gap_measurable (n:=n) _ (mul_pos hθ hr)
  have p := positive β lo even r hr u k
  have a : Z ≤ M * θ + G * (1-θ) := by
    rw [mass,total,← integral_indicator h,← integral_mul_const,← integral_mul_const,
      ← ModeProduct.partition β lo even]
    have b := integrable (n:=n) β r hr u k
    rw [← integral_add (b.mul_const _) ((b.indicator h).mul_const _)]
    refine integral_mono (ModeProduct.integrable _ _)
      ((b.mul_const _).add ((b.indicator h).mul_const _)) (fun A => ?_)
    by_cases y : A ∈ E
    · rw [Set.indicator_of_mem y]
      change ModeProduct.density β A 0 ≤ density β A r k * θ + density β A r k * (1-θ)
      rw [← mul_add,add_sub_cancel, mul_one]
      exact base β A r k
    rw [Set.indicator_of_notMem y,zero_mul,add_zero]
    change ModeProduct.density β A 0 ≤ density β A r k * θ
    rw [ModeProduct.density,density,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bad _ r k θ hθ hk y) (gauge_density_nonnegative β A)
  have b := div_le_div_of_nonneg_right a p.le
  rwa [add_div,mul_div_cancel_left₀ _ p.ne',← div_mul_eq_mul_div] at b

end

end
end XuGap.CappedModes
#print axioms XuGap.CappedModes.density
#print axioms XuGap.CappedModes.total
#print axioms XuGap.CappedModes.gap
#print axioms XuGap.CappedModes.mass
#print axioms XuGap.CappedModes.fraction
#print axioms XuGap.CappedModes.borel
#print axioms XuGap.CappedModes.gap_measurable
#print axioms XuGap.CappedModes.density_nonneg
#print axioms XuGap.CappedModes.base
#print axioms XuGap.CappedModes.integrable
#print axioms XuGap.CappedModes.lower
#print axioms XuGap.CappedModes.positive
#print axioms XuGap.CappedModes.probability
#print axioms XuGap.CappedModes.floor
#print axioms XuGap.CappedModes.ceiling
