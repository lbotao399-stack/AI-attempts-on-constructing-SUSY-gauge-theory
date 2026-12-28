import XuGap.PairedProfiles

/-!
# Fixed-period constants and positive margins of the magnetic test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Matrix
open scoped ComplexOrder Matrix

variable {X K : Type*} [MeasurableSpace X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The parameters of (1), (9) and (10) of gap_twisted_pair_dec27
are fixed before varying the microscopic depth or the larger period. -/
structure MagneticScales where
  n : ℕ
  a : ℝ
  h : ℝ
  C : ℝ
  x : ℝ
  c : ℝ
  upper : ℝ
  hn : 0 < n
  ha : 0 < a
  hh : 0 < h
  hc : 0 < c
  hu : 0 < upper

variable (S : MagneticScales)

def MagneticScales.period : ℝ := S.n * S.a
def MagneticScales.volume : ℝ := (S.c * (S.n:ℝ)⁻¹ ^ 12) ^ (4*S.n^4)
def MagneticScales.gauge : ℝ := Real.exp (-S.C * (1+S.x) * (S.n:ℝ)^4)
def MagneticScales.reduced : ℝ := (S.c / (S.n:ℝ)) ^ (6*S.n^4-4)
def MagneticScales.weight : ℝ := S.a^8 * S.h⁻¹ ^ 4

theorem MagneticScales.period_pos : 0 < S.period :=
  mul_pos (Nat.cast_pos.mpr S.hn) S.ha

theorem MagneticScales.volume_pos : 0 < S.volume :=
  pow_pos (mul_pos S.hc (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr S.hn)) _)) _

theorem MagneticScales.gauge_pos : 0 < S.gauge := Real.exp_pos _

theorem MagneticScales.reduced_pos : 0 < S.reduced :=
  pow_pos (div_pos S.hc (Nat.cast_pos.mpr S.hn)) _

theorem MagneticScales.weight_pos : 0 < S.weight :=
  mul_pos (pow_pos S.ha _) (pow_pos (inv_pos.mpr S.hh) _)

variable [TopologicalSpace X] (T : SmoothPair X K)

def MagneticScales.patch : ℝ := S.gauge * S.reduced * S.weight * (T.minimum_f * T.minimum_g)
def MagneticScales.numerator : ℝ := S.volume * S.patch T
def MagneticScales.profiles : ℝ :=
  S.period^8 * (∫ z, T.f z ∂T.μ) * (∫ z, T.g z ∂T.μ)

theorem MagneticScales.patch_pos : 0 < S.patch T :=
  mul_pos (mul_pos (mul_pos S.gauge_pos S.reduced_pos) S.weight_pos)
    (mul_pos T.minimum_f_pos T.minimum_g_pos)

theorem MagneticScales.numerator_pos : 0 < S.numerator T :=
  mul_pos S.volume_pos (S.patch_pos T)

theorem profile_total {f : X → ℝ} {μ : Measure X} [μ.IsOpenPosMeasure]
    (h : 0 ≤ f) (i : Integrable f μ) (c : Continuous f) (p : ∃ z, 0 < f z) :
    0 < ∫ z, f z ∂μ := by
  obtain ⟨z,hz⟩ := p
  exact (integral_pos_iff_support_of_nonneg h i).mpr
    (c.isOpen_support.measure_pos μ ⟨z,hz.ne'⟩)

theorem MagneticScales.profiles_pos (a : Integrable T.f T.μ) (b : Integrable T.g T.μ) :
    0 < S.profiles T := by
  letI := T.open_pos
  exact mul_pos (mul_pos (pow_pos S.period_pos _)
    (profile_total T.left.sign a T.regular_f T.positive_f))
    (profile_total T.right.sign b T.regular_g T.positive_g)


#print axioms XuGap.MagneticScales.period_pos
#print axioms XuGap.MagneticScales.volume_pos
#print axioms XuGap.MagneticScales.gauge_pos
#print axioms XuGap.MagneticScales.reduced_pos
#print axioms XuGap.MagneticScales.weight_pos
#print axioms XuGap.MagneticScales.patch_pos
#print axioms XuGap.MagneticScales.numerator_pos
#print axioms XuGap.profile_total
#print axioms XuGap.MagneticScales.profiles_pos

end XuGap
