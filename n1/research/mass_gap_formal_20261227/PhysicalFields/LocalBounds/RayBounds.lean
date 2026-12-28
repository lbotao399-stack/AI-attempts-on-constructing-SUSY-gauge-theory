import LocalBounds.EightWords

/-!
# Logarithmic integration of the eight physical products

A fixed positive cutoff gives a compact log interval. The entire
smoothing sequence has one constant majorant on that interval.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {q : Charges g φ} {z : Z} {w : Momentum} {v : ℂ}
    {x y : ℕ → ℝ → physicalSite q z w}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

def Compose.scaledRay {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b A : ℝ) (f : ℕ → ℝ → E) (g : ℝ → E)
    (cont : ∀ j, Continuous (f j))
    (point : ∀ t : ℝ, 0 < t → Tendsto (fun j => f j t) atTop (𝓝 (g t)))
    (bound : ∀ t : ℝ, 0 < t → ∀ j, ‖f j t‖ ≤ A) :
    RayLimit b (fun j t => halfDistance t • f j t) (fun t => halfDistance t • g t) where
  bound := fun _ => halfDistance b * A
  cost := integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  measurable j := ((show Continuous halfDistance by unfold halfDistance; fun_prop).smul
    (cont j)).aestronglyMeasurable
  uniform j t ht := by
    have hp (r : ℝ) : 0 ≤ halfDistance r := by unfold halfDistance; positivity
    rw [norm_smul,Real.norm_of_nonneg (hp _)]
    exact mul_le_mul (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ht.2) zero_le_two)
      (bound _ ht.1 _) (norm_nonneg _) (hp b)
  point t ht := (point t ht.1).const_smul _

def Compose.gradientLimit (v : ℂ) (x y : ℕ → ℝ → physicalSite q z w)
    (e : ℝ) (t : ℝ) : Op H :=
  halfDistance t • (limUnder atTop (siteBlock v x y e 6 (Real.exp t)) -
    limUnder atTop (siteBlock v x y e 7 (Real.exp t)))

variable {A : ℝ}

def Compose.gradientRay (h : ∀ (i : Fin 8) (r : ℝ), 1 ≤ r →
      CauchySeq (siteBlock v x y e i r) ∧ ∀ j, ‖siteBlock v x y e i r j‖ ≤ A)
    (cont : ∀ i j, Continuous fun t => siteBlock v x y e i (Real.exp t) j) :
    RayLimit (Displace.stop e) (gradientWord v x y e) (gradientLimit v x y e) := by
  let f (i : Fin 8) (j : ℕ) (t : ℝ) := siteBlock v x y e i (Real.exp t) j
  refine scaledRay _ (A+A) (fun j t => f 6 j t - f 7 j t)
    (fun t => limUnder atTop (siteBlock v x y e 6 (Real.exp t)) -
      limUnder atTop (siteBlock v x y e 7 (Real.exp t))) (fun j =>
        (cont 6 j).sub (cont 7 j)) ?_ ?_
  · intro t ht
    have h₁ i := h i (Real.exp t) (Real.one_le_exp_iff.mpr ht.le)
    exact (cauchy_lim (h₁ 6).1).sub (cauchy_lim (h₁ 7).1)
  · intro t ht j
    have h₁ i := (h i (Real.exp t) (Real.one_le_exp_iff.mpr ht.le)).2 j
    exact (norm_sub_le _ _).trans (add_le_add (h₁ 6) (h₁ 7))

def Compose.middleRay (h : ∀ (i : Fin 8) (r : ℝ), 1 ≤ r →
      CauchySeq (siteBlock v x y e i r) ∧ ∀ j, ‖siteBlock v x y e i r j‖ ≤ A)
    (cont : ∀ i j, Continuous fun t => siteBlock v x y e i (Real.exp t) j) :
    RayLimit (Displace.stop e) (fun j t => (separatedSix v x y j).m (Real.exp t) e)
      (fun t => (limitSix (separatedSix v x y)).m (Real.exp t) e) := by
  let f (i : Fin 8) (j : ℕ) (t : ℝ) := siteBlock v x y e i (Real.exp t) j
  let g (i : Fin 8) (t : ℝ) := limUnder atTop (siteBlock v x y e i (Real.exp t))
  refine scaledRay _ (A+A+(A+A))
    (fun j t => f 0 j t - f 1 j t + (f 2 j t + f 3 j t))
    (fun t => g 0 t - g 1 t + (g 2 t + g 3 t))
    (fun j => ((cont 0 j).sub (cont 1 j)).add ((cont 2 j).add (cont 3 j))) ?_ ?_
  · intro t ht
    have h₁ i := cauchy_lim (h i (Real.exp t) (Real.one_le_exp_iff.mpr ht.le)).1
    exact ((h₁ 0).sub (h₁ 1)).add ((h₁ 2).add (h₁ 3))
  · intro t ht j
    have h₁ i := (h i (Real.exp t) (Real.one_le_exp_iff.mpr ht.le)).2 j
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (h₁ 0) (h₁ 1)))
      ((norm_add_le _ _).trans (add_le_add (h₁ 2) (h₁ 3))))

theorem Compose.far_read (he : e ∈ Ioc (0:ℝ) 1)
    (h : ∀ (i : Fin 8) (r : ℝ), 1 ≤ r → CauchySeq (siteBlock v x y e i r))
    (d : CompactTransfer)
    (tests : ∀ j, PairTests (x j) (y j) v (waveRead m he.1.le d) B) :
    let P := limitSix (separatedSix v x y)
    Tendsto (fun j => (physicalPair he.1 d (tests j)).W (Displace.stop e)) atTop
      (𝓝 (operatorTest m e d (P.asig e⁻¹ e + P.siga e⁻¹ e))) := by
  have hfar := cauchy_far (six_of_eight
    (fun i => h i e⁻¹ ((one_le_inv₀ he.1).mpr he.2)))
  refine (((operatorTest m e d).continuous.tendsto _).comp hfar).congr'
    (Eventually.of_forall fun j => ?_)
  simpa only [Function.comp_apply,Displace.stop,Real.exp_log (inv_pos.mpr he.1)] using
    (physical_far he.1 d j (tests j) (Displace.stop e)).symm

#print axioms XuGap.Compose.far_read
end XuGap
