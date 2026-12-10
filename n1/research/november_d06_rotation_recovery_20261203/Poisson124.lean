import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Neighborhoods
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Finite eigen-sewing, normal-order and pole obstruction guards; not a formal
construction of the Wilson thermal Hilbert space or proof of the analytic continuation. -/
namespace D06R124Poisson

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- No inverse electric: undo J* in the true T eigenrelation. -/
theorem unsewSite (jS : E ≃ₗ[ℚ] E) (k j : E →ₗ[ℚ] E) (x : E) {l : ℚ}
    (hl : l ≠ 0) (hx : jS (k (j x)) = l • x) :
    jS.symm x = l⁻¹ • k (j x) := by
  apply jS.injective
  simp [hx, smul_smul, hl]

/-- Unique preimage on this column, with no inverse on the whole space. -/
theorem inverseElectricOnColumn (k : E →ₗ[ℚ] E) (hk : Function.Injective k)
    (v w : E) (l : ℚ) (h : k v = l⁻¹ • k w) : v = l⁻¹ • w := by
  apply hk
  simpa using h

/-- Two powers consumed, not a charged midpoint projector. -/
theorem thermalTwoPowers (l s : ℚ) (n : ℕ) (h : l ≠ 0) :
    l ^ (n+2) * ((1/l)^2*s) = l^n*s := by
  rw [pow_add]
  field_simp

/-- The inserted correction is ADDED to the ordered genuine product. -/
theorem restoreCollision {R : Type*} [Ring R] (c raw mark contact : R)
    (h : mark = raw - c * contact) : raw = mark + c * contact := by
  rw [h]
  abel

/-- A nonremovable pole cannot agree with an analytic numerator times its vanishing divisor. -/
theorem poleGuard {K : Type*} [Field K] {d p f a : K}
    (hd : d = 0) (hp : p ≠ 0) (hf : f ≠ 0) : d * a ≠ p * f := by
  rw [hd, zero_mul]
  exact Ne.symm (mul_ne_zero hp hf)

/-- The same pair of charged leading residues adds rather than cancels. -/
theorem doubledResidue {p : ℚ} (hp : p ≠ 0) : p+p ≠ 0 := by
  rw [← two_mul]
  exact mul_ne_zero (by norm_num) hp

/-- Finite witness for the spectral-basis inference. -/
theorem nonzeroColumn {ι : Type*} [Fintype ι] (c f : ι → ℚ)
    (h : (∑ i, c i * f i) ≠ 0) : ∃ i, f i ≠ 0 := by
  by_contra! hn
  simp [hn] at h

open Filter Topology

/-- At fixed cutoff a compact smoothing of a reflexive Hilbert domain has closed
images of the bounded closed balls. Off its range, approximating preimage norms
actually tend to infinity, not just along one subsequence. -/
theorem rangeEscape {V W : Type*} [Norm V] [TopologicalSpace W]
    (op : V → W) (v : ℕ → V) (y : W)
    (hc : ∀ R : ℝ, IsClosed (op '' {x : V | ‖x‖ ≤ R}))
    (hy : y ∉ Set.range op)
    (ht : Tendsto (fun n => op (v n)) atTop (𝓝 y)) :
    Tendsto (fun n => ‖v n‖) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  have he : y ∉ op '' {x : V | ‖x‖ ≤ R} := by
    rintro ⟨x, _, h⟩
    exact hy ⟨x, h⟩
  have hv := ht ((hc R).compl_mem_nhds he)
  filter_upwards [hv] with n hn
  by_contra! h
  exact hn ⟨v n, h.le, rfl⟩

#print axioms rangeEscape

/-- Combine the two orderings only after reflecting the true symbol. -/
theorem symmetrizedPair (q u A B : ℚ) :
    (1-q)*(A+B) + (q*u-u)*(B+A) = (1-q)*(1-u)*(A+B) := by ring

#print axioms symmetrizedPair
#print axioms unsewSite
#print axioms inverseElectricOnColumn
#print axioms thermalTwoPowers
#print axioms restoreCollision
#print axioms poleGuard
#print axioms doubledResidue
#print axioms nonzeroColumn
end D06R124Poisson
