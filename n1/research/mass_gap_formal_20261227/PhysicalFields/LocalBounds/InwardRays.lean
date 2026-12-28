import LocalBounds.InwardWords
/-!
# Inward motion limits of the two actual logarithmic velocities

The constants in this argument can depend on the compact time segment.
No domination across a collision is inferred.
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

def Compose.inward_scaled {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b A : ℝ) (f : ℕ → ℝ → E) (h : ℝ → E)
    (cont : ∀ j, Continuous (f j))
    (point : ∀ t, Tendsto (fun j => f j t) atTop (𝓝 (h t)))
    (bound : ∀ t ∈ Icc (0:ℝ) b, ∀ j, ‖f j t‖ ≤ A) :
    RayLimit b (fun j t => halfDistance (-t) • f j t) (fun t => halfDistance (-t) • h t) where
  bound := fun _ => A
  cost := integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  measurable j := ((show Continuous (fun t => halfDistance (-t)) by
      unfold halfDistance; fun_prop).smul (cont j)).aestronglyMeasurable
  uniform j t ht := by
    have h₀ : 0 ≤ halfDistance (-t) := by unfold halfDistance; positivity
    have h₁ : halfDistance (-t) ≤ 1 := by
      unfold halfDistance
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)]
    rw [norm_smul,Real.norm_of_nonneg h₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (bound t ⟨ht.1.le,ht.2⟩ j)
  point t _ := (point t).const_smul _

variable [CompleteSpace B] {A : ℝ}

def Compose.first_inward (he : 0 < e) (hx : ∀ j, weakSite B v (x j))
    (hc : ∀ i r, 0 < r → CauchySeq (siteBlock 0 x x e i r))
    (b : ℝ) (bd : ∀ i, ∀ t ∈ Icc (0:ℝ) b, ∀ j, ‖siteBlock 0 x x e i (Real.exp (-t)) j‖ ≤ A) :
    RayLimit b (fun j t => (inwardPair he hx j).N (-t)) (inwardN x e) := by
  let f (i : Fin 8) (j : ℕ) (t : ℝ) := siteBlock 0 x x e i (Real.exp (-t)) j
  have cont (i : Fin 8) (j : ℕ) : Continuous (f i j) :=
    (smooth_words he (fun k => full_orbit (hx k)) (fun k => full_orbit (hx k)) i j).comp
      continuous_neg
  simp_rw [inward_N]
  refine inward_scaled b (A+A) (fun j t => f 6 j t - f 7 j t)
    (fun t => inwardWord x e 6 t - inwardWord x e 7 t)
    (fun j => (cont 6 j).sub (cont 7 j)) ?_ ?_
  · intro t
    exact (cauchy_lim (hc 6 _ (Real.exp_pos _))).sub (cauchy_lim (hc 7 _ (Real.exp_pos _)))
  · intro t ht j
    exact (norm_sub_le _ _).trans (add_le_add (bd 6 t ht j) (bd 7 t ht j))

def Compose.second_inward (he : 0 < e) (hx : ∀ j, weakSite B v (x j))
    (hc : ∀ i r, 0 < r → CauchySeq (siteBlock 0 x x e i r))
    (b : ℝ) (bd : ∀ i, ∀ t ∈ Icc (0:ℝ) b, ∀ j, ‖siteBlock 0 x x e i (Real.exp (-t)) j‖ ≤ A) :
    RayLimit b (fun j t => (inwardPair he hx j).M (-t)) (inwardM x e) := by
  let f (i : Fin 8) (j : ℕ) (t : ℝ) := siteBlock 0 x x e i (Real.exp (-t)) j
  have cont (i : Fin 8) (j : ℕ) : Continuous (f i j) :=
    (smooth_words he (fun k => full_orbit (hx k)) (fun k => full_orbit (hx k)) i j).comp
      continuous_neg
  simp_rw [inward_M]
  refine inward_scaled b (A+A+(A+A))
    (fun j t => f 0 j t - f 1 j t + (f 2 j t + f 3 j t))
    (fun t => inwardWord x e 0 t - inwardWord x e 1 t +
      (inwardWord x e 2 t + inwardWord x e 3 t))
    (fun j => ((cont 0 j).sub (cont 1 j)).add ((cont 2 j).add (cont 3 j))) ?_ ?_
  · intro t
    have h i := cauchy_lim (hc i _ (Real.exp_pos (-t)))
    exact ((h 0).sub (h 1)).add ((h 2).add (h 3))
  · intro t ht j
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (bd 0 t ht j) (bd 1 t ht j)))
      ((norm_add_le _ _).trans (add_le_add (bd 2 t ht j) (bd 3 t ht j))))



theorem Compose.inward_integral (he : 0 < e) (hx : ∀ j, weakSite B v (x j))
    (hc : ∀ i r, 0 < r → CauchySeq (siteBlock 0 x x e i r))
    (b : ℝ) (hb : 0 ≤ b)
    (bd : ∀ i, ∀ t ∈ Icc (0:ℝ) b, ∀ j, ‖siteBlock 0 x x e i (Real.exp (-t)) j‖ ≤ A) :
    inwardU x e 0 = inwardU x e b +
      (bareP g he.le z (∫ t in (0:ℝ)..b, inwardN x e t) +
       bareQ q he.le z (∫ t in (0:ℝ)..b, inwardM x e t)) := by
  let L := first_inward he hx hc b bd
  let R := second_inward he hx hc b bd
  have f := ((bareP g he.le z).continuous.tendsto _).comp (L.integral hb)
  have h := ((bareQ q he.le z).continuous.tendsto _).comp (R.integral hb)
  refine tendsto_nhds_unique (inward_U_limit he hx hc 0)
    (((inward_U_limit he hx hc b).add (f.add h)).congr' ?_)
  filter_upwards with j
  have eq := log_displacement (bareP g he.le z) (bareQ q he.le z)
    (fun t => -(inwardPair he hx j).W (-t)) _ _ 0 b (L.smear hb j) (R.smear hb j)
    (fun t _ => (inwardPair he hx j).inward t)
  simp only [Function.comp_apply,← eq]
  abel

#print axioms XuGap.Compose.inward_integral
end XuGap
