import ChargeLimit.BornSigned

/-! Exact finite-cutoff linearity on ordered tests. In the
microscopic defect this follows only after the contact terms drop. -/
noncomputable section
open Paper Filter Set
open scoped SchwartzMap Topology
namespace ChargeLimit.Born
open Ordered LatticeWard Tubes
open Physical (partialTest TestFamily dilate)
variable {D : Data} {L : Regulators} {g : Test} {q : 𝓢(Points 2,ℂ)}
variable {z y u v : ℂ} {r : ℕ → ℝ} {c : ℕ → ℂ}
open GNS
variable {A C : ℕ → Coefficients} {G : ℕ → Cube.Normalizer}
variable {a b : ℕ → ℂ}

lemma signed_linear (hl : L.Scaling) (hq : TimeOrdered q) (n : ℕ) (hn : L.β n ≠ 0)
    (z y : ℂ) : signed L hl.cutoff q z y n =
      z * signed L hl.cutoff q 1 0 n + y * signed L hl.cutoff q 0 1 n := by
  simp only [signed,breakingSequence,LatticeWard.failure,
    joint (L.N n) (L.a n) hn hl.cutoff (hl.parity n) _ _ _ _ hq,
    signed_last,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Clover.split_euclidean z y]
  ring

open ChargeLimit.Finite Contact

lemma clover_linear (hl : L.Scaling) (h : ∀ n, Cube.Equivariant (G n))
    (hq : TimeOrdered q) (n : ℕ) (hn : L.β n ≠ 0) (z y : ℂ) :
    clover L hl.cutoff G q z y n =
      z * clover L hl.cutoff G q 1 0 n + y * clover L hl.cutoff G q 0 1 n := by
  simp only [clover,measuredSequence,Cube.family,
    measured_eq _ hn hl.cutoff (hl.parity n) ((h n).admissible _ _ _) _ _ _ hq,
    stepped,inserted,(h n).current_eq,one_mul,zero_mul,
    Clover.split_pair (smooth_letters _ _ _).tame _ hl.cutoff z y,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

end ChargeLimit.Born
