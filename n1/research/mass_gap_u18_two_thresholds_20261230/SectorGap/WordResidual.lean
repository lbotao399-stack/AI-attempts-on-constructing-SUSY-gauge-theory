import SectorGap.WordCover
import SectorGap.WordPanel

/-!
# The two lists in a single scalar test

The ordinary list has m - d entries. The derivative list has 4d.
No map on the labels, null space, or limiting functional enters the
finite calculation. The coefficients need not be linear in this lemma.
-/

noncomputable section
namespace SectorGap.Handoff
open Module Filter Topology

variable {V W I : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {d e : ℕ}

abbrev Checks (V : Type*) [AddCommGroup V] [Module ℂ V] (d : ℕ) :=
  Fin (finrank ℂ V - d) ⊕ (Fin 4 × Fin d)

theorem count_checks (V : Type*) [AddCommGroup V] [Module ℂ V] (d : ℕ) :
    Fintype.card (Checks V d) = (finrank ℂ V - d) + 4*d := by
  simp [Checks]

variable (T : Panel V I d) (U : Panel W I e)

def residual (A : I → V → ℂ) (B : Fin 4 → I → V → ℂ)
    (p : V → ℂ) (r : Fin 4 → V → ℂ) (q : W → ℂ) : Checks V d → ℂ
  | .inl j => p (T.extra j) - ∑ k, p (T.x k) * A (T.probe k) (T.extra j)
  | .inr (μ,j) => r μ (T.x j) - ∑ k, q (U.x k) * B μ (U.probe k) (T.x j)

theorem rows_zero (A : I → V → ℂ) (B : Fin 4 → I → V → ℂ)
    (p : V → ℂ) (r : Fin 4 → V → ℂ) (q : W → ℂ) :
    (∀ i, residual T U A B p r q i = 0) ↔
      (∀ j, p (T.extra j) = ∑ k, p (T.x k) * A (T.probe k) (T.extra j)) ∧
      (∀ μ j, r μ (T.x j) = ∑ k, q (U.x k) * B μ (U.probe k) (T.x j)) := by
  refine ⟨fun h => ⟨fun j => sub_eq_zero.mp (h (.inl j)),
    fun μ j => sub_eq_zero.mp (h (.inr (μ,j)))⟩,?_⟩
  rintro ⟨ha,hb⟩ (j|⟨μ,j⟩)
  · exact sub_eq_zero.mpr (ha j)
  · exact sub_eq_zero.mpr (hb μ j)

theorem residual_limit
    {F : stage → I → V → ℂ} {G : stage → Fin 4 → I → V → ℂ}
    {u : stage → V → ℂ} {v : stage → Fin 4 → V → ℂ} {w : stage → W → ℂ}
    {A : I → V → ℂ} {B : Fin 4 → I → V → ℂ}
    {p : V → ℂ} {r : Fin 4 → V → ℂ} {q : W → ℂ}
    (ha : ∀ i x, Tendsto (fun a => F a i x) tails (𝓝 (A i x)))
    (hb : ∀ μ i x, Tendsto (fun a => G a μ i x) tails (𝓝 (B μ i x)))
    (hp : ∀ x, Tendsto (fun a => u a x) tails (𝓝 (p x)))
    (hr : ∀ μ x, Tendsto (fun a => v a μ x) tails (𝓝 (r μ x)))
    (hq : ∀ x, Tendsto (fun a => w a x) tails (𝓝 (q x))) (i : Checks V d) :
    Tendsto (fun a => residual T U (F a) (G a) (u a) (v a) (w a) i)
      tails (𝓝 (residual T U A B p r q i)) := by
  rcases i with j | ⟨μ,j⟩
  · exact (hp _).sub (tendsto_finset_sum _ fun k _ => (hp _).mul (ha _ _))
  · exact (hr _ _).sub (tendsto_finset_sum _ fun k _ => (hq _).mul (hb _ _ _))

#print axioms SectorGap.Handoff.count_checks
#print axioms SectorGap.Handoff.rows_zero
#print axioms SectorGap.Handoff.residual_limit
end SectorGap.Handoff
