import XuGap.OriginalU05EnergyUniformFull851
import XuGap.OriginalU05BoundedDeficitSign851
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The fixed cutoff family

The first index labels period 3^i, the second the depth sequence shifted by lK.
The two measures are restrictions of *one* Lebesgue measure. No signed trace,
negative integral, recursion bound or vanishing energy is a field of Estimates.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace XuGap.Sprint80

abbrev Family := ℕ → ℕ → ℝ → ℝ

def vol (i : ℕ) : ℝ := (3 : ℝ) ^ (4 * i)

theorem vol_pos (i : ℕ) : 0 < vol i := by unfold vol; positivity

theorem vol_step (i k : ℕ) : vol i / vol (i+k) = (vol k)⁻¹ := by
  have h : vol (i+k) = vol i * vol k := by simp only [vol, mul_add, pow_add]
  rw [h]; field_simp [(vol_pos i).ne', (vol_pos k).ne']

structure Boxes where
  c : ℝ
  T : ℝ
  k : ℕ
  p : ℝ
  b : ℝ
  θ : ℝ
  C : ℝ
  D : ℝ
  m : Family
  a : Family
  κ : Family
  H : Family
  r : Family
  dr : Family
  bad : ℕ → ℕ → Set ℝ
  hc : 1 ≤ c
  hT : c < T
  hk : 0 < k
  hp : 0 < p
  hb : p ≤ b
  hθ : 0 < θ
  hC : 0 ≤ C
  finite : ∀ i l, (bad i l).Finite

namespace Boxes

variable (B : Boxes)
abbrev I := Icc (0 : ℝ) B.T
abbrev J := Icc B.c B.T
abbrev full : Measure ℝ := volume.restrict B.I
abbrev inner : Measure ℝ := volume.restrict B.J
def good : Set ℝ := {x | x ∈ B.I ∧ ∀ i l, x ∉ B.bad i l}
def e : Family := fun i l x => -B.m i l x / B.a i l x
def negE : Family := fun i l x => max (-B.e i l x) 0
def E := NativeSchwartz.originalU05EnergyNegSup851 B.full B.e
def v : Family := fun i l x => -(Real.log (B.r i l x)) / vol i
def u (i l : ℕ) := sSup (B.v i l '' B.J)
def U (i : ℕ) := sSup (range (B.u i))
def ρ := (vol B.k)⁻¹
def cost (i : ℕ) := B.U i / (4*B.p) + (1+B.b/B.p)*B.E i

theorem c_nonneg : 0 ≤ B.c := zero_le_one.trans B.hc

theorem sub : B.J ⊆ B.I := Icc_subset_Icc B.c_nonneg le_rfl

theorem inner_le : B.inner ≤ B.full := Measure.restrict_mono B.sub le_rfl

theorem ae_good : ∀ᵐ x ∂B.full, x ∈ B.good := by
  have h (i l : ℕ) : ∀ᵐ x ∂B.full, x ∉ B.bad i l :=
    ae_mono Measure.restrict_le_self (ae_iff.mpr (by simpa using (B.finite i l).measure_zero volume))
  exact (ae_restrict_mem measurableSet_Icc).and
    (ae_all_iff.mpr fun i => ae_all_iff.mpr (h i))

theorem inner_ne : B.inner ≠ 0 := by
  intro h
  have hm := congrArg (fun μ : Measure ℝ => μ univ) h
  simp [inner, J, Real.volume_Icc, not_le_of_gt B.hT] at hm

theorem rho_nn : 0 ≤ B.ρ := (inv_pos.mpr (vol_pos B.k)).le

theorem rho_lt : B.ρ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1:ℝ) < 3) (by have := B.hk; omega))

/-- The scalar content of (13), Lemma 6(a,b) and the compactness and sign
used in Lemma 7. Only the ratio of the two coefficients needs measurability.
The exceptional sets may contain the endpoints. -/
structure Estimates : Prop where
  coeff : ∀ i l x, x ∈ B.I → B.p ≤ B.κ i l x ∧ B.κ i l x ≤ B.b
  measκ : ∀ i l, AEStronglyMeasurable (B.κ i l) B.full
  mease : ∀ i l, AEStronglyMeasurable (B.e i l) B.full
  measH : ∀ i l, Measurable (B.H i l)
  nnH : ∀ i l, ∀ᵐ x ∂B.full, 0 ≤ B.H i l x
  expInt : ∀ i l, Integrable (fun x => Real.exp (B.θ * B.H i l x)) B.full
  expBound : ∀ i l, (∫ x, Real.exp (B.θ * B.H i l x) ∂B.full) ≤ B.D
  upper : ∀ i l, ∀ᵐ x ∂B.full, |B.e i l x| ≤ B.C * Real.exp (B.θ / 2 * B.H i l x)
  compact : ∀ K : ℝ, ∀ (n l : ℕ → ℕ) (x : ℕ → ℝ),
    StrictMono n → (∀ j, x j ∈ B.good ∧ B.H (n j) (l j) (x j) ≤ K) →
    ∃ (s : ℕ → ℕ) (m₀ a₀ : ℝ), StrictMono s ∧ m₀ ≤ 0 ∧ 0 < a₀ ∧
      Tendsto (fun j => B.m (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 m₀) ∧
      Tendsto (fun j => B.a (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 a₀)

namespace Estimates
variable {B} (h : B.Estimates)
include h

theorem energy (i l : ℕ) : Integrable (B.e i l) B.full := by
  apply ((h.expInt i l).const_mul B.C).mono' (h.mease i l)
  filter_upwards [h.upper i l, h.nnH i l] with x hx hn
  rw [Real.norm_eq_abs]
  exact hx.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (half_le_self B.hθ.le) hn)) B.hC)

theorem negative (i l : ℕ) : Integrable (B.negE i l) B.full :=
  (h.energy i l).neg.sup (integrable_zero ℝ ℝ B.full)

theorem weighted (i l : ℕ) {f : ℝ → ℝ} (hf : Integrable f B.full) :
    Integrable (fun x => B.κ i l x * f x) B.full := by
  apply hf.bdd_mul' (c := B.b) (h.measκ i l)
  filter_upwards [B.ae_good] with x hx
  obtain ⟨hl, hu⟩ := h.coeff i l x hx.1
  rwa [Real.norm_eq_abs, abs_of_nonneg (B.hp.le.trans hl)]

theorem upperNeg (i l : ℕ) :
    ∀ᵐ x ∂B.full, B.negE i l x ≤ B.C * Real.exp (B.θ / 2 * B.H i l x) := by
  filter_upwards [h.upper i l] with x hx
  exact (max_le (neg_le_abs _) (abs_nonneg _)).trans hx

theorem neg_le (i l : ℕ) : (∫ x, B.negE i l x ∂B.full) ≤ B.E i :=
  le_csSup (NativeSchwartz.originalU05EnergyNeg_finite851 B.full B.e B.H h.energy
    B.hθ B.hC h.expInt h.expBound h.upperNeg i) ⟨l,rfl⟩

theorem neg_zero : Tendsto B.E atTop (𝓝 0) :=
  NativeSchwartz.originalU05NegativeTail_sup_tendsto851 B.full B.H B.negE h.negative
    (fun _ _ => Eventually.of_forall fun _ => le_max_right _ _) B.hθ B.hC
    h.expInt h.expBound h.upperNeg
    (NativeSchwartz.originalU05BoundedDeficitSign_ae851 B.full B.good B.ae_good
      B.H B.m B.a h.compact)

end Estimates
end Boxes
end XuGap.Sprint80

#print axioms XuGap.Sprint80.vol_pos
#print axioms XuGap.Sprint80.vol_step
#print axioms XuGap.Sprint80.Boxes.c_nonneg
#print axioms XuGap.Sprint80.Boxes.sub
#print axioms XuGap.Sprint80.Boxes.inner_le
#print axioms XuGap.Sprint80.Boxes.ae_good
#print axioms XuGap.Sprint80.Boxes.inner_ne
#print axioms XuGap.Sprint80.Boxes.rho_nn
#print axioms XuGap.Sprint80.Boxes.rho_lt
#print axioms XuGap.Sprint80.Boxes.Estimates.energy
#print axioms XuGap.Sprint80.Boxes.Estimates.negative
#print axioms XuGap.Sprint80.Boxes.Estimates.weighted
#print axioms XuGap.Sprint80.Boxes.Estimates.upperNeg
#print axioms XuGap.Sprint80.Boxes.Estimates.neg_le
#print axioms XuGap.Sprint80.Boxes.Estimates.neg_zero
