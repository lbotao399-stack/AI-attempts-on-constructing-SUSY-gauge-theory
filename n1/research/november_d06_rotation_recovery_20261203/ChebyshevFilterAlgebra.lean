import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite receipts for Chebyshev filtering and independent-set conditional
projections. No Markov process, locality theorem or Wilson law is formalized. -/
open scoped BigOperators
open Polynomial
namespace D06.Round79

theorem affine_endpoint (δ : ℝ) (h : δ≠1) :
    2*1/(1-δ)-1=(1+δ)/(1-δ) := by
  have h' : 1-δ≠0 := by intro z; apply h; linarith
  field_simp [h']
  ring

theorem filter_endpoint (T : ℝ → ℝ) (δ : ℝ) (h : δ≠1)
    (hden : T ((1+δ)/(1-δ))≠0) :
    T (2*1/(1-δ)-1)/T ((1+δ)/(1-δ))=1 := by
  rw [affine_endpoint δ h, div_self hden]

/-- The polynomial factor required for local cancellation, exactly. -/
theorem filter_factor (p : Polynomial ℝ) (hp : p.eval 1=1) :
    ∃ B : Polynomial ℝ, 1-p^2=(1-X)*B := by
  have hroot : IsRoot (1-p^2) (1:ℝ) := by
    simp [IsRoot,hp]
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hroot
  refine ⟨-q, ?_⟩
  rw [hq]
  simp only [map_one]
  ring

theorem factor_ring {R : Type*} [CommRing R] (x p q : R)
    (hp : p=1+(x-1)*q) :
    1-p^2=(1-x)*(q*(1+p)) := by rw [hp]; ring

/-- Orthogonal projection complement in a unital star ring. -/
theorem projection_complement {R : Type*} [Ring R] [StarRing R]
    (P : R) (hP : P*P=P) (hstar : star P=P) :
    star (1-P)*(1-P)=1-P ∧ P*(1-P)=0 := by
  simp only [star_sub,star_one,hstar]
  constructor <;> noncomm_ring [hP]

/-- A finite convex average of positive contractions remains a positive
contraction at the level of its quadratic form. -/
theorem average_form {ι : Type*} (s : Finset ι) (w q : ι → ℝ) (C : ℝ)
    (hw0 : ∀ i ∈ s, 0≤w i) (hw : ∑ i ∈ s, w i=1)
    (hq : ∀ i ∈ s, 0≤q i) (hC : ∀ i ∈ s, q i≤C) :
    0≤∑ i ∈ s, w i*q i ∧ (∑ i ∈ s, w i*q i)≤C := by
  constructor
  · exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw0 i hi) (hq i hi))
  · calc
      _ ≤ ∑ i ∈ s, w i*C := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hC i hi) (hw0 i hi))
      _ = _ := by rw [←Finset.sum_mul,hw,one_mul]

theorem centred_covariance {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (a b : ℝ) (hw : ∑ i ∈ s, w i=1)
    (hf : ∑ i ∈ s, w i*f i=a) (hg : ∑ i ∈ s, w i*g i=b) :
    (∑ i ∈ s, w i*(f i-a)*(g i-b)) =
      (∑ i ∈ s, w i*f i*g i)-a*b := by
  calc
    _ = ∑ i ∈ s, (w i*f i*g i - (w i*f i)*b - a*(w i*g i)+a*b*w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
        ←Finset.sum_mul,←Finset.mul_sum,←Finset.mul_sum,hf,hg,hw,mul_one]
      ring

/-- Decoupled active reads on a factored conditional fibre. -/
theorem product_fibre {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p f : ι → ℝ) (q g : κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, p i*q j*f i*g j) =
      (∑ i ∈ s, p i*f i)*(∑ j ∈ t, q j*g j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem filter_gain (p ε : ℝ) (_hε : 0≤ε) (h : |p|≤ε) :
    1-ε^2≤1-p^2 := by
  have hpm := abs_le.mp h
  nlinarith [mul_nonneg (show 0≤ε-p by linarith) (show 0≤ε+p by linarith)]

#print axioms affine_endpoint
#print axioms filter_endpoint
#print axioms filter_factor
#print axioms factor_ring
#print axioms projection_complement
#print axioms average_form
#print axioms centred_covariance
#print axioms product_fibre
#print axioms filter_gain
end D06.Round79
