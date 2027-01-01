import SectorGap.Orientation
import Mathlib.Order.Filter.Curry

/-!
# Ordered limits and the real square root

The calibrated field need not be real as an operator. It is the one
specified scalar reading of the field that takes two real values.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace SectorGap

theorem Point.successive {α β γ : Type*} [TopologicalSpace γ] {l : Filter α} {m : Filter β}
    {f : α × β → γ} {b : α → γ} {a : γ}
    (inner : ∀ᶠ i in l, Tendsto (fun j => f (i,j)) m (𝓝 (b i))) (outer : Tendsto b l (𝓝 a)) :
    Tendsto f (l.curry m) (𝓝 a) := by
  intro s hs
  have near : ∀ᶠ x in 𝓝 a, x ∈ s := hs
  refine mem_curry_iff.mpr ?_
  filter_upwards [inner,outer.eventually near.eventually_nhds] with i hi h
  exact hi h

/-- The inner cutoff may depend on the outer period. -/
def boxes : Filter (ℕ × ℕ) := atTop.curry atTop

theorem boxes_nonempty : NeBot boxes := by
  refine ⟨fun h => ?_⟩
  have bad : (∅ : Set (ℕ × ℕ)) ∈ boxes := by rw [h]; simp
  obtain ⟨i,hi⟩ := (mem_curry_iff.mp bad).exists
  obtain ⟨j,hj⟩ := hi.exists
  exact hj

theorem real_from_response {η : ℂ} {u v : ℝ} {z : ℕ × ℕ → ℂ} (hu : 0 < u) (hv : 0 < v)
    (a : Tendsto z boxes (𝓝 (η * (u:ℂ) * (v:ℂ)))) (e : ∀ i, (z i).im = 0) :
    η.im = 0 := by
  haveI := boxes_nonempty
  have t : Tendsto (fun i => (z i).im) boxes (𝓝 (η * (u:ℂ) * (v:ℂ)).im) :=
    (Complex.continuous_im.tendsto _).comp a
  have t₀ : Tendsto (fun i => (z i).im) boxes (𝓝 0) := by
    simp only [e]
    exact tendsto_const_nhds
  have zero := tendsto_nhds_unique t t₀
  simpa [Complex.mul_im,hu.ne',hv.ne'] using zero

def RealValues {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (A : Set Λ)
    (z : Λ → ℂ) (p δ : ℝ) : Prop :=
  0 < p ∧ Real.sqrt δ ≤ p ∧
    (∀ x ∈ A, z x = (p : ℂ) ∨ z x = -(p : ℂ)) ∧ Balanced μ z p (-p) ∧
    ∃ S U : Set Λ, MeasurableSet S ∧ MeasurableSet U ∧ Disjoint S U ∧
      S ⊆ {x | x ∈ A ∧ z x = (p:ℂ)} ∧ U ⊆ {x | x ∈ A ∧ z x = -(p:ℂ)} ∧
      μ.real S = 1/2 ∧ μ.real U = 1/2

theorem real_values {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} {A : Set Λ}
    {z : Λ → ℂ} {δ u : ℝ} (h : Oriented μ A z δ)
    (sq : ∀ x ∈ A, z x ^ 2 = (u : ℂ)) (pos : 0 < δ) (low : δ ≤ u) :
    RealValues μ A z (Real.sqrt u) δ := by
  obtain ⟨a,ha,d,_,p,_,opp,_,law,half⟩ := h
  have v := pos.trans_le low
  have j : (Real.sqrt u : ℂ)^2 = (u:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt v.le]
  have signs (x : Λ) (hx : x ∈ A) := sq_eq_sq_iff_eq_or_eq_neg.mp ((sq x hx).trans j.symm)
  have e : z a = (Real.sqrt u : ℂ) := by
    rcases signs a ha with k | k
    · exact k
    rw [k,Complex.neg_re,Complex.ofReal_re] at p
    exact (p.not_le (neg_nonpos.mpr (Real.sqrt_nonneg _))).elim
  rw [opp,e] at law half
  exact ⟨Real.sqrt_pos.2 v,Real.sqrt_le_sqrt low,signs,law,half⟩

theorem real_pin {b c w z : ℂ} (read : c * w = conj z) (u : ℝ)
    (value : b * z = (u:ℂ) ∨ b * z = -(u:ℂ)) : (conj b * c) * w = b * z := by
  rw [mul_assoc,read,← map_mul]
  rcases value with e | e <;> rw [e] <;> simp

end SectorGap

#print axioms SectorGap.Point.successive
#print axioms SectorGap.boxes_nonempty
#print axioms SectorGap.real_from_response
#print axioms SectorGap.real_values
#print axioms SectorGap.real_pin
