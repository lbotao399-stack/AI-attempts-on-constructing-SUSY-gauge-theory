import SectorGap.WordPanel

/-!
# Transfer of one linear relation between successive spaces

The ordinary tests use only the extra columns. Given the ordinary
tests on both levels, the derivative test uses only the measured
columns. The same second panel is used for all derivative directions.
-/

noncomputable section
namespace SectorGap.Handoff.Panel
open Module

variable {V I L : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup L] [Module ℂ L] {d : ℕ} {T : Panel V I d}
  {A : I → V →ₗ[ℂ] ℂ} {π : V →ₗ[ℂ] L}

theorem Dual.extra_iff (h : T.Dual A)
    (zero : ∀ v, π v = 0 → ∀ i, A i v = 0)
    (rank : d + finrank ℂ (LinearMap.ker π) = finrank ℂ V)
    (p : V →ₗ[ℂ] ℂ) :
    (∀ j, p (T.extra j) = ∑ k, p (T.x k) * A (T.probe k) (T.extra j)) ↔
    (∀ v, π v = 0 → p v = 0) := by
  simp only [← model_apply]
  exact ⟨fun f => descent_of_fit p (h.extend p f) zero,
    fun f j => LinearMap.congr_fun (h.descent zero rank p f) (T.extra j)⟩

theorem Dual.vanish (h : T.Dual A)
    (zero : ∀ v, π v = 0 → ∀ i, A i v = 0)
    (rank : d + finrank ℂ (LinearMap.ker π) = finrank ℂ V)
    (p : V →ₗ[ℂ] ℂ) (hp : ∀ v, π v = 0 → p v = 0)
    (hv : ∀ j, p (T.x j) = 0) (v : V) : p v = 0 := by
  have eq := LinearMap.congr_fun (h.descent zero rank p hp) v
  rw [eq, model_apply]
  simp [hv]

variable {W M : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup M] [Module ℂ M] {e : ℕ} {U : Panel W I e}
  {B : I → W →ₗ[ℂ] ℂ} {ρ : W →ₗ[ℂ] M}

/-- On the first panel p denotes the periodic reading with the
derivative on the test. In the second panel q uses the original
test. Both have already passed the ordinary comparison. -/
theorem Dual.derivative_iff (h : T.Dual A) (k : U.Dual B)
    (zero : ∀ v, π v = 0 → ∀ i, A i v = 0)
    (rank : d + finrank ℂ (LinearMap.ker π) = finrank ℂ V)
    (zero' : ∀ w, ρ w = 0 → ∀ i, B i w = 0)
    (rank' : e + finrank ℂ (LinearMap.ker ρ) = finrank ℂ W)
    (D : V →ₗ[ℂ] W) (dh : ∀ v, π v = 0 → ρ (D v) = 0)
    (DA : I → V → ℂ) (parts : ∀ i v, DA i v = -B i (D v))
    (p : V →ₗ[ℂ] ℂ) (q : W →ₗ[ℂ] ℂ)
    (hp : ∀ v, π v = 0 → p v = 0) (hq : ∀ w, ρ w = 0 → q w = 0) :
    (∀ j, p (T.x j) = ∑ a, q (U.x a) * DA (U.probe a) (T.x j)) ↔
    (∀ v, q (D v) + p v = 0) := by
  have expand (v : V) : (∑ a, q (U.x a) * DA (U.probe a) v) = -q (D v) := by
    have eq := LinearMap.congr_fun (k.descent zero' rank' q hq) (D v)
    simp only [parts,mul_neg,Finset.sum_neg_distrib,← model_apply]
    exact congrArg Neg.neg eq.symm
  simp only [expand]
  constructor
  · intro hx
    let r := q.comp D + p
    have hr : ∀ v, π v = 0 → r v = 0 := by
      intro v hv
      change q (D v) + p v = 0
      rw [hq _ (dh v hv), hp _ hv, add_zero]
    refine h.vanish zero rank r hr fun j => ?_
    change q (D (T.x j)) + p (T.x j) = 0
    rw [hx,add_neg_cancel]
  · intro a j
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact a _)

#print axioms SectorGap.Handoff.Panel.Dual.extra_iff
#print axioms SectorGap.Handoff.Panel.Dual.vanish
#print axioms SectorGap.Handoff.Panel.Dual.derivative_iff
end SectorGap.Handoff.Panel
