import MassGapBootstrap
import XuGap.Superalgebra

/-!
# Invariance of the spectral subspaces under unbounded charges

A bound on the powers of the Hamiltonian excludes all energies above
the cutoff. Only the Hamiltonian is assumed to reduce the projections.
-/

noncomputable section

open Filter Topology

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D : Submodule ℂ H}

/-- Spectral projection properties for a nonnegative Hamiltonian on D. -/
structure EnergyCut (G : Module.End ℂ D) (P : ℝ → H →L[ℂ] H) : Prop where
  domain : ∀ E, 0 ≤ E → ∀ x, P E x ∈ D
  contract : ∀ E, 0 ≤ E → ‖P E‖ ≤ 1
  hermitian : ∀ E, 0 ≤ E → ∀ x y, ⟪P E x,y⟫_ℂ = ⟪x,P E y⟫_ℂ
  idem : ∀ E, 0 ≤ E → ∀ x, P E (P E x) = P E x
  reduce : ∀ E (h : 0 ≤ E) (x : D),
    P E (G x) = (G ⟨P E x,domain E h x⟩ : H)
  low : ∀ E, 0 ≤ E → ∀ x : D, P E x = (x : H) → ‖G x‖ ≤ E * ‖x‖
  high : ∀ F, 0 ≤ F → ∀ x : D, F * ‖(x : H) - P F x‖ ≤ ‖(G x : H) - P F (G x)‖
  right : ∀ E, 0 ≤ E → ∀ x, (∀ F, E < F → P F x = x) → P E x = x

variable {G : Module.End ℂ D} {P : ℝ → H →L[ℂ] H} {E : ℝ}

theorem EnergyCut.low_powers (r : EnergyCut G P) (he : 0 ≤ E)
    {ψ : D} (hψ : P E ψ = (ψ : H)) (n : ℕ) :
    P E ((G^n) ψ) = ((G^n) ψ : H) ∧ ‖(G^n) ψ‖ ≤ E^n * ‖ψ‖ := by
  induction n with
  | zero => simpa only [pow_zero, Module.End.one_apply, one_mul, le_refl, and_true] using hψ
  | succ n ih =>
    rw [pow_succ', pow_succ' E, Module.End.mul_apply, mul_assoc]
    constructor
    · rw [r.reduce E he, show (⟨P E ((G ^ n) ψ), r.domain E he _⟩ : D) = (G ^ n) ψ
        from Subtype.ext ih.1]
    · exact (r.low E he _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 he)

theorem EnergyCut.high_powers (r : EnergyCut G P) (he : 0 ≤ E) (ψ : D) (n : ℕ) :
    E^n * ‖(ψ : H) - P E ψ‖ ≤ ‖((G^n) ψ : H) - P E ((G^n) ψ)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' E, pow_succ' G, Module.End.mul_apply, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih he).trans (r.high E he _)

theorem EnergyCut.of_powers (r : EnergyCut G P) (he : 0 ≤ E) {ψ : D} (K : ℝ)
    (hb : ∀ n : ℕ, ‖(G^n) ψ‖ ≤ E^n * K) : P E ψ = (ψ : H) := by
  apply r.right E he
  intro F hf
  have hF := he.trans_lt hf
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg he hF.le)
    ((div_lt_one hF).mpr hf)).mul_const (2*K)
  rw [zero_mul] at ht
  have hu : ‖(ψ : H) - P F ψ‖ ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards with n
    have hp := (P F).le_of_opNorm_le (r.contract F hF.le) ((G^n) ψ : H)
    rw [one_mul, Submodule.norm_coe] at hp
    have hu := (r.high_powers hF.le ψ n).trans (norm_sub_le _ _)
    rw [Submodule.norm_coe] at hu
    rw [div_pow, ← mul_div_right_comm, le_div_iff₀ (by positivity : 0 < F^n),
      mul_comm _ (F^n)]
    nlinarith [hb n]
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hu)).symm

theorem EnergyCut.preserve (r : EnergyCut G P) (he : 0 ≤ E)
    (A : Module.End ℂ D) (comm : Commute G A) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ ψ : D, ‖G ψ‖ ≤ E * ‖ψ‖ → ‖A ψ‖ ≤ C * ‖ψ‖)
    {ψ : D} (hψ : P E ψ = (ψ : H)) : P E (A ψ) = (A ψ : H) := by
  apply r.of_powers he (C * ‖ψ‖)
  intro n
  have h := r.low_powers he hψ n
  rw [← Module.End.mul_apply, (comm.pow_left n).eq, Module.End.mul_apply, mul_left_comm]
  exact (bound _ (r.low E he _ h.1)).trans (mul_le_mul_of_nonneg_left h.2 hc)

variable {S : Superalgebra D}

theorem Superalgebra.preserve (S : Superalgebra D) (r : EnergyCut (S.P 0) P) (he : 0 ≤ E)
    {ψ : D} (hψ : P E ψ = (ψ : H)) (i : Fin 2) :
    P E (S.Q i ψ) = (S.Q i ψ : H) ∧ P E (S.bar i ψ) = (S.bar i ψ : H) := by
  have hp : 0 ≤ 2 * Real.sqrt E := by positivity
  exact ⟨r.preserve he _ (S.commQ 0 i) hp (fun x h => (S.charge_bound x i he h).1) hψ,
    r.preserve he _ (S.commBar 0 i) hp (fun x h => (S.charge_bound x i he h).2) hψ⟩

end XuGap
