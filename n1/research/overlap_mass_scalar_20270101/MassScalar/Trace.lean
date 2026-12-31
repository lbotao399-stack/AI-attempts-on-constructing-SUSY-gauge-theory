import LatticeDag.Split.Charges.WardMultiplet

/-! The unbarred variation is a fixed linear combination of two current entries, even at r = 0. Transport that combination as a tensor. -/

noncomputable section

open Filter Topology Set Function
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Charges LatticeDag.WardLabels
namespace MassScalar

variable {T : Theory}

theorem resolved (cv : CurrentVariationsT T) (i j k) :
    T.δ i (T.bi T.R j k) =
      (1/3 : ℂ) • T.bi (fun μ => T.J μ i) j k +
      (2/3 : ℂ) • T.bi (fun μ => T.J μ j) i k := by
  rw [cv.δR, show 4 * T.r / 3 * eps i j = (2/3 : ℂ) * (2 * T.r * eps i j) by ring,
      ← smul_smul, ← cv.J_trace i j k]
  module

theorem last_first {M : Type*} [AddCommMonoid M] (f : Fin 2 → Fin 2 → Fin 2 → M) :
    (∑ j, ∑ k, ∑ i, f i j k) = ∑ i, ∑ j, ∑ k, f i j k := by
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem tensor_action (cs : CurrentSpinT T) (A B : SL2) (i j k) :
    T.rot (A,B) (T.bi (fun μ => T.J μ i) j k) =
    ∑ a, ∑ b, ∑ c, ((A⁻¹).1 i a * ((A⁻¹).1 j b * (B⁻¹).1 k c)) •
      T.bi (fun μ => T.J μ a) b c := by
  rw [cs.J]
  conv_rhs => rw [← last_first]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun a _ => by rw [mul_comm]

theorem transport (cs : CurrentSpinT T) (cv : CurrentVariationsT T) (A B : SL2) (i j k) :
    T.rot (A,B) (T.δ i (T.bi T.R j k)) =
    ∑ a, ∑ b, ∑ c, ((A⁻¹).1 i a * ((A⁻¹).1 j b * (B⁻¹).1 k c)) • T.δ a (T.bi T.R b c) := by
  rw [resolved cv, map_add, map_smul, map_smul, tensor_action cs]
  have swap : T.rot (A,B) (T.bi (fun μ => T.J μ j) i k) =
      ∑ a, ∑ b, ∑ c, ((A⁻¹).1 i a * ((A⁻¹).1 j b * (B⁻¹).1 k c)) •
        T.bi (fun μ => T.J μ b) a c := by
    rw [tensor_action cs, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by rw [mul_left_comm]
  rw [swap]
  simp only [resolved cv, Finset.smul_sum, smul_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by rw [smul_comm (1/3 : ℂ), smul_comm (2/3 : ℂ)]

end MassScalar

#print axioms MassScalar.resolved
#print axioms MassScalar.last_first
#print axioms MassScalar.tensor_action
#print axioms MassScalar.transport
