import ActualConnectedAverage

/-! Exact [0,a0]^4 normalized grid and continuum averages for (7). The
uniform-replacement step and continuum integral continuity are proved;
Riemann quadrature for the fixed continuous limiting coefficient is kept as
a separately named supplier, not confused with convergence of C. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Log
open Step17Prep.Exponent Step17Prep.TranslationAverage Step17Prep.Product Step18.Canonical Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

abbrev Coordinates := Fin 4 → ℝ

def cell (a0 : ℝ) : Set Coordinates := Set.Icc 0 (fun _ => a0)

theorem cell_compact (a0 : ℝ) : IsCompact (cell a0) := isCompact_Icc

def gridPoint (a : ℝ) (M : ℕ+) (r : Residues M) : Coordinates := fun μ => a*(r μ).val

theorem gridPoint_mem (a a0 : ℝ) (M : ℕ+) (r : Residues M)
    (ha : 0 < a) (hM : a*(M.val:ℝ)=a0) : gridPoint a M r ∈ cell a0 := by
  constructor
  · intro μ
    change 0 ≤ a*((r μ).val:ℝ)
    positivity
  · intro μ
    change a*((r μ).val:ℝ) ≤ a0
    have h : ((r μ).val:ℝ) ≤ M.val := Nat.cast_le.mpr (r μ).val_lt.le
    exact (mul_le_mul_of_nonneg_left h ha.le).trans (le_of_eq hM)

/-- Normalized exact residue-grid quadrature. -/
def gridAverage (a : ℝ) (M : ℕ+) (f : Coordinates → ℂ) : ℂ :=
  ((M.val:ℂ)^4)⁻¹ * ∑ r : Residues M, f (gridPoint a M r)

def translatedCoeff (F : Coeff Letter) (x : Coordinates) : Coeff Letter :=
  pullback (translateLetter (WithLp.toLp 2 x)) F

/-- The average is definitionally the same P_N on the actual translated
product source coefficients, not an independent quadrature rule. -/
theorem gridAverage_coeff (a : ℝ) (M : ℕ+) (F : Coeff Letter) (w : List Letter) :
    gridAverage a M (fun x => translatedCoeff F x w) = averagedScalar a M F w := by
  unfold gridAverage translatedCoeff averagedScalar avg avgWith pullback
  rfl

theorem translatedLog (Z : Coeff Letter) (x : Coordinates) :
    translatedCoeff (actualLog grade Z) x = actualLog grade (translatedCoeff Z x) :=
  pullback_log grade _ (translateLetter_grade _) Z

/-- Uniform perturbation of the grid samples propagates with constant one,
independent of M, including the exact four-dimensional normalization. -/
theorem gridAverage_diff (a a0 : ℝ) (M : ℕ+) (f g : Coordinates → ℂ) (ε : ℝ)
    (ha : 0<a) (hM : a*(M.val:ℝ)=a0)
    (h : ∀ x∈cell a0, ‖f x-g x‖≤ε) :
    ‖gridAverage a M f-gridAverage a M g‖≤ε := by
  have hn : (M.val:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.pos.ne'
  unfold gridAverage
  rw [← mul_sub,← Finset.sum_sub_distrib,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((M.val:ℝ)^4)⁻¹ * ∑ r : Residues M, ‖f (gridPoint a M r)-g (gridPoint a M r)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((M.val:ℝ)^4)⁻¹ * ∑ _r : Residues M, ε :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => h _ (gridPoint_mem a a0 M r ha hM)) (by positivity)
    _ = ε := by
      rw [Finset.sum_const,Finset.card_univ,residue_card,nsmul_eq_mul,Nat.cast_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hn)]

/-- Continuous cell integral, with exactly the original normalization a0^-4.
Quadrature consistency with this integral on fixed continuous profiles is the
pure-analysis supplier below; it does not mention C or the approximating K_n. -/
def cellAverage (a0 : ℝ) (f : Coordinates → ℂ) : ℂ :=
  ((a0:ℂ)^4)⁻¹ * ∫ x in cell a0, f x ∂volume

/-- Uniform perturbations on this fixed cell propagate with constant one to
the continuum integral, when the actual profiles are integrable. -/
theorem cellAverage_diff (a0 : ℝ) (ha : 0<a0) (f g : Coordinates → ℂ) (ε : ℝ)
    (hf : IntegrableOn f (cell a0)) (hg : IntegrableOn g (cell a0))
    (h : ∀ x∈cell a0, ‖f x-g x‖≤ε) : ‖cellAverage a0 f-cellAverage a0 g‖≤ε := by
  have hv : (volume (cell a0)).toReal = a0^4 := by
    change (volume (Set.Icc (fun _ : Fin 4 => (0:ℝ)) (fun _ => a0))).toReal = a0^4
    rw [Real.volume_Icc_pi_toReal (fun _ : Fin 4 => ha.le)]
    simp
  have hfinite : volume (cell a0) < ⊤ := (cell_compact a0).measure_lt_top
  have hn : a0 ≠ 0 := ha.ne'
  unfold cellAverage
  rw [← mul_sub,← integral_sub hf hg,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha.le]
  calc
    _ ≤ (a0^4)⁻¹ * (ε*(volume (cell a0)).toReal) :=
      mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hfinite h) (by positivity)
    _ = ε := by rw [hv,mul_comm ε,inv_mul_cancel_left₀ (pow_ne_zero _ hn)]

/-- Grid limits with moving mesh and uniformly convergent coefficients:
replace samples by the fixed limiting coefficient at cost ≤ sup error, then
use the ordinary quadrature theorem for that FIXED limiting coefficient. -/
theorem gridAverage_tendsto_of_uniform (a0 : ℝ) (a : ℕ → ℝ) (M : ℕ → ℕ+)
    (fn : ℕ → Coordinates → ℂ) (f : Coordinates → ℂ)
    (hmesh : ∀ᶠ n in atTop,0<a n ∧ a n*((M n).val:ℝ)=a0)
    (hu : ∀ ε>0,∀ᶠ n in atTop,∀ x∈cell a0,‖fn n x-f x‖<ε)
    (quadrature : Tendsto (fun n => gridAverage (a n) (M n) f) atTop (𝓝 (cellAverage a0 f))) :
    Tendsto (fun n => gridAverage (a n) (M n) (fn n)) atTop (𝓝 (cellAverage a0 f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε2 : 0<ε/2 := by positivity
  filter_upwards [hmesh,hu _ hε2,Metric.tendsto_nhds.mp quadrature _ hε2] with n hn huf hq
  have he := gridAverage_diff (a n) a0 (M n) (fn n) f (ε/2) hn.1 hn.2 (fun x hx => (huf x hx).le)
  rw [dist_eq_norm] at hq ⊢
  have hh : gridAverage (a n) (M n) (fn n)-cellAverage a0 f =
      (gridAverage (a n) (M n) (fn n)-gridAverage (a n) (M n) f)+
        (gridAverage (a n) (M n) f-cellAverage a0 f) := by ring
  rw [hh]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Continuum average continuity at the outer volume limit is a consequence
of the actual same compact-cell uniformity, not a separate convergence of C. -/
theorem cellAverage_tendsto_of_uniform (a0 : ℝ) (ha : 0<a0)
    (fn : ℕ → Coordinates → ℂ) (f : Coordinates → ℂ)
    (hin : ∀ n,IntegrableOn (fn n) (cell a0)) (hf : IntegrableOn f (cell a0))
    (hu : ∀ ε>0,∀ᶠ n in atTop,∀ x∈cell a0,‖fn n x-f x‖<ε) :
    Tendsto (fun n => cellAverage a0 (fn n)) atTop (𝓝 (cellAverage a0 f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε2 : 0<ε/2 := by positivity
  filter_upwards [hu _ hε2] with n hn
  rw [dist_eq_norm]
  exact (cellAverage_diff a0 ha _ _ _ (hin n) hf (fun x hx => (hn x hx).le)).trans_lt (by linarith)

#print axioms cell_compact
#print axioms gridPoint_mem
#print axioms gridAverage_coeff
#print axioms gridAverage_diff
#print axioms cellAverage_diff
#print axioms gridAverage_tendsto_of_uniform
#print axioms cellAverage_tendsto_of_uniform
end Step17Prep.Log
