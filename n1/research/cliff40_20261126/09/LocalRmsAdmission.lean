import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic

/-- A local mixture bound, not a global simultaneous-event estimate. -/
theorem localBadMomentPrice (good bad p s : ℝ)
    (hp : 0 ≤ p) (_hp1 : p ≤ 1)
    (hg : 0 ≤ good) (hb : bad ≤ 4)
    (hs : s ≤ good*(1-p)+bad*p) :
    s ≤ good+4*p := by
  have h1 : good*(1-p) ≤ good := by
    calc
      good*(1-p) ≤ good*1 := mul_le_mul_of_nonneg_left (by linarith) hg
      _ = good := by ring
  have h2 := mul_le_mul_of_nonneg_right hb hp
  linarith

/-- Scalar endpoint of a perturbation-based pin admission. -/
theorem actualPinAdmission (b r e : ℝ)
    (hr : b/2 ≤ r) (he : e ≤ b/4) : b/4 ≤ r-e := by
  linarith

/-- Operator error from a given local squared defect is checked without
    an assumption about the simultaneous good-field probability. -/
theorem rmsThreshold (c s gamma : ℝ)
    (hc : 0 < c) (_hs : 0 ≤ s)
    (hgamma : 0 ≤ gamma)
    (hsmall : s^2 ≤ (gamma/(4*c))^2) :
    c*s ≤ gamma/4 := by
  have hq : 0 ≤ gamma/(4*c) := by positivity
  have hle : s ≤ gamma/(4*c) := by nlinarith
  calc
    c*s ≤ c*(gamma/(4*c)) := mul_le_mul_of_nonneg_left hle hc.le
    _ = gamma/4 := by
      field_simp [ne_of_gt hc]

#print axioms localBadMomentPrice
#print axioms actualPinAdmission
#print axioms rmsThreshold

open scoped BigOperators

/-- Finite probability Cauchy–Schwarz: apply to a deterministic test
    of one local defect before taking an operator supremum. -/
theorem finiteLawRms {ι : Type*} (s : Finset ι) (p e : ι → ℝ) (σ : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : 0 ≤ σ)
    (hnorm : ∑ i ∈ s, p i = 1)
    (hm : ∑ i ∈ s, p i * (e i)^2 ≤ σ^2) :
    ∑ i ∈ s, p i * e i ≤ σ := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => p i * e i) (f := p) (g := fun i => p i * (e i)^2) hp
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun i hi => by ring_nf; exact le_rfl)
  rw [hnorm, one_mul] at h
  have h2 := h.trans hm
  nlinarith

#print axioms finiteLawRms

/-- A finite-law bilinear-test bridge: pay the RMS of each defect
    on fixed inputs before taking an operator supremum. For the Schur
    expansion use three contributions, including the resolvent term.
    The pointwise term decomposition and moment hypotheses are explicit. -/
theorem finiteLawDefectBridge {ι κ : Type*}
    (s : Finset ι) (t : Finset κ)
    (p b : ι → ℝ) (c σ : κ → ℝ) (e : κ → ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hnorm : ∑ i ∈ s, p i = 1)
    (hc : ∀ j ∈ t, 0 ≤ c j)
    (hs : ∀ j ∈ t, 0 ≤ σ j)
    (hpoint : ∀ i ∈ s, |b i| ≤ ∑ j ∈ t, c j * e j i)
    (hmom : ∀ j ∈ t, ∑ i ∈ s, p i * (e j i)^2 ≤ (σ j)^2) :
    |∑ i ∈ s, p i * b i| ≤ ∑ j ∈ t, c j * σ j := by
  calc
    |∑ i ∈ s, p i * b i| ≤ ∑ i ∈ s, |p i * b i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, p i * |b i| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul, abs_of_nonneg (hp i hi)]
    _ ≤ ∑ i ∈ s, p i * (∑ j ∈ t, c j * e j i) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpoint i hi) (hp i hi))
    _ = ∑ j ∈ t, c j * (∑ i ∈ s, p i * e j i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ j ∈ t, c j * σ j :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
        (finiteLawRms s p (e j) (σ j) hp (hs j hj) hnorm (hmom j hj)) (hc j hj))

#print axioms finiteLawDefectBridge
