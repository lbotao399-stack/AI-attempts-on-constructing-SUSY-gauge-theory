import ReducedHeights.Absolute

/-! Sum the first surviving coefficient on each fixed-nullity set. The resulting polynomial omits all higher insertions on lower-nullity sets. -/
namespace XuGap.ReducedHeights
noncomputable section
open scoped BigOperators

section
open MeasureTheory ActualFiniteSU2OverlapU01
open KernelOrder (nullity)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (l : ℕ) (a : ℝ) (ha : 0 < a)
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)

def density := ∑ i ∈ Finset.range (l+1), KernelOrder.density β U i * a^i

def series := ∑ i ∈ Finset.range (l+1), KernelOrder.moment (n:=n) β i * a^i

theorem outside (e : 2*l < nullity U) : density β U l a = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have t := Finset.mem_range.mp hi
  rw [KernelOrder.outside β U i (by omega),zero_mul]

include lo even

theorem single (j : ℕ) (b : j ≤ l) (e : nullity U = 2*j) :
    density β U l a = ModeProduct.density β U (nullity U) * a^j := by
  rw [density,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),
    KernelOrder.reduced β U lo even j e]
  intro i _ hi
  rw [KernelOrder.outside β U i (by omega),zero_mul]

theorem integrable_density : Integrable (fun A : Config n => density β A l a) law :=
  integrable_finsetSum _ (fun i _ => (KernelOrder.integrable β lo even i).mul_const (a^i))

theorem total : (∫ A : Config n, density β A l a ∂law) = series (n:=n) β l a := by
  unfold density
  rw [integral_finsetSum _ (fun i _ => (KernelOrder.integrable β lo even i).mul_const (a^i))]
  simp only [series,KernelOrder.moment,integral_mul_const]

theorem zero : series (n:=n) β 0 a = base := by
  simp [series,KernelOrder.vacuum β lo even]

include ha

theorem lower : base ≤ series (n:=n) β l a := by
  have y := Finset.single_le_sum (f:=fun i => KernelOrder.moment (n:=n) β i * a^i)
    (fun i _ => mul_nonneg (KernelOrder.moment_nonnegative β lo even i) (pow_nonneg ha.le _))
    (show 0 ∈ Finset.range (l+1) by simp)
  simpa only [series,KernelOrder.vacuum β lo even,pow_zero,mul_one] using y

theorem upper : series (n:=n) β l a ≤ MassPolynomial.series (n:=n) β l a :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (KernelOrder.upper β lo even i) (pow_nonneg ha.le _)

end

/-! The finite word pays only the coefficient supported at its exact kernel dimension. The bound is zero above the number of gluino positions. -/
section
open HeightBalance (rows borel)
open KernelOrder (nullity)
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open scoped Matrix Matrix.Norms.L2Operator
open OrderedBound (length)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n)
    {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
    (B : Fin k → ℝ) (p : ∀ A, gaugeDensity β A ≠ 0 → ∀ i, a^2 * length (F A i) ≤ B i)
    (M : ℝ) (hM : 0 ≤ M)
    (w : Config n → (Fin k → ℝ) → ℂ)
    (z : Measurable (fun y : Config n × (Fin k → ℝ) => w y.1 y.2))
    (u : ∀ A, gaugeDensity β A ≠ 0 → ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      allowed a s x M (w A x))
local notation "Q" => fun A => rows A a s (F A)
local notation "C" => M * (PairedCells.count k * ∏ i, B i)
local notation "V" => fun A : Config n => HeightLabels.mass A β Q w
local notation "J" => fun A : Config n => HeightLabels.joint A β Q w
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => fun A : Config n => density β A (s.card/2) a
local notation "I" => series (n:=n) β (s.card/2) a

include lo even ha p hM u

theorem gauge : V U ≤ G U * C := by
  dsimp only
  rw [HeightLabels.mass_sum U _ (HeightLabels.resolutionAt U)]
  by_cases g : gaugeDensity β U = 0
  · simp [density,KernelOrder.density,MassPolynomial.density,g,Set.indicator]
  have t := KernelOrder.twice β U g lo even
  by_cases h : s.card < nullity U
  · rw [vanish β U g _ (HeightLabels.resolutionAt U) a ha s (F U) (w U) h,
      outside β U _ a (by omega),zero_mul,mul_zero]
  rw [single β U lo even _ a _ (by omega) t,ModeProduct.density]
  have y := sum β U g even _ (HeightLabels.resolutionAt U) a ha s (F U)
    M hM B (p U g) (w U) (u U g)
  have e : (Real.sqrt a)^(nullity U) = a^(KernelOrder.orderAtZero U) := by
    rw [t,pow_mul,Real.sq_sqrt ha.le]
  rw [e] at y
  simp only [mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left y (gauge_density_nonnegative β U)

include b z

theorem integrable : Integrable V law :=
  HeightLabels.integrable β Q (borel a s F b) w z _
    ((integrable_density β lo even _ a).mul_const _)
    (fun A => gauge β A lo even a ha s F B p M hM w u)

theorem tested (E : Set (Config n)) :
    ‖∫ A in E, J A ∂law‖ ≤ ∫ A in E, V A ∂law :=
  HeightLabels.test β Q (borel a s F b) w z _
    ((integrable_density β lo even _ a).mul_const _)
    (fun A => gauge β A lo even a ha s F B p M hM w u) E

end

/-! Normalize by the original massless denominator. The only remaining spectral multiplier is the finite sum of coefficients restricted to exact nullities. -/
section
open HeightBalance (rows borel)
open KernelOrder (nullity)
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open scoped Matrix Matrix.Norms.L2Operator
open OrderedBound (length)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n)
    {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
    (B : Fin k → ℝ) (p : ∀ A, gaugeDensity β A ≠ 0 → ∀ i, a^2 * length (F A i) ≤ B i)
    (M : ℝ) (hM : 0 ≤ M)
    (w : Config n → (Fin k → ℝ) → ℂ)
    (z : Measurable (fun y : Config n × (Fin k → ℝ) => w y.1 y.2))
    (u : ∀ A, gaugeDensity β A ≠ 0 → ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      allowed a s x M (w A x))
local notation "Q" => fun A => rows A a s (F A)
local notation "C" => M * (PairedCells.count k * ∏ i, B i)
local notation "V" => fun A : Config n => HeightLabels.mass A β Q w
local notation "J" => fun A : Config n => HeightLabels.joint A β Q w
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => fun A : Config n => density β A (s.card/2) a
local notation "I" => series (n:=n) β (s.card/2) a
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include lo even ha b p hM z u

theorem event (S : Set (Config n)) :
    (∫ A in S, V A ∂law) / base ≤ ((∫ A in S, G A ∂law) / base) * C := by
  rw [div_mul_eq_mul_div,← integral_mul_const]
  exact div_le_div_of_nonneg_right (integral_mono
    (integrable β lo even a ha s F b B p M hM w z u).integrableOn
    ((integrable_density β lo even _ a).mul_const _).integrableOn
    (fun A => gauge β A lo even a ha s F B p M hM w u))
      (BareBound.zero_mass β lo even).le

theorem absolute : (∫ A, V A ∂law) / base ≤ (I / base) * C := by
  have y := event β lo even a ha s F b B p M hM w z u Set.univ
  dsimp only at y
  rwa [Measure.restrict_univ,total β lo even] at y

theorem physical :
    ‖(∫ A, J A ∂law) / denominator (n:=n) β masslessTuning‖ ≤ (I / base) * C := by
  have hn := BareBound.zero_mass β lo even
  have e := tested β lo even a ha s F b B p M hM w z u Set.univ
  rw [Measure.restrict_univ] at e
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  exact (div_le_div_of_nonneg_right e hn.le).trans
    (absolute β lo even a ha s F b B p M hM w z u)

include L hE forced in
theorem crossing :
    (∫ x in E, ρ x.1 x.2 * V x.1 ∂joint) / base ≤ Real.exp (-t) * ((I / base) * C) := by
  haveI := BlockNoise.finite n
  rw [div_le_iff₀ (BareBound.zero_mass β lo even),mul_assoc]
  exact (PathMaximum.weighted L E hE forced (integrable β lo even a ha s F b B p M hM w z u)
    (fun A => HeightLabels.nonnegative A β Q w)).trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (BareBound.zero_mass β lo even)).mp
        (absolute β lo even a ha s F b B p M hM w z u)) (Real.exp_pos _).le)

end

end
end XuGap.ReducedHeights
#print axioms XuGap.ReducedHeights.density
#print axioms XuGap.ReducedHeights.series
#print axioms XuGap.ReducedHeights.outside
#print axioms XuGap.ReducedHeights.single
#print axioms XuGap.ReducedHeights.integrable_density
#print axioms XuGap.ReducedHeights.total
#print axioms XuGap.ReducedHeights.zero
#print axioms XuGap.ReducedHeights.lower
#print axioms XuGap.ReducedHeights.upper
#print axioms XuGap.ReducedHeights.gauge
#print axioms XuGap.ReducedHeights.integrable
#print axioms XuGap.ReducedHeights.tested
#print axioms XuGap.ReducedHeights.event
#print axioms XuGap.ReducedHeights.absolute
#print axioms XuGap.ReducedHeights.physical
#print axioms XuGap.ReducedHeights.crossing
