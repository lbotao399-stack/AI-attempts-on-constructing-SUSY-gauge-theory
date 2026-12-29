import OddShell.SpinWords
import XuGap.TensorBasis

/-! The measured action on pure pairs determines the expansion for every vector in a spin block. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {G V : Type} [AddCommGroup V] [Module ℂ V]
    (M : G → Module.End ℂ WeylPair)

theorem spinWordSums.pair (m n : ℕ) (u d : WeylPair)
    (i : Fin (m+1) × Fin (n+1)) :
    (fun g => spinPairPower m n (M g u) (dottedMap (M g) d) i) ∈ spinWordSums M ℂ := by
  have left (j : Fin 2) : (fun g => M g u j) ∈ spinWordSums M ℂ :=
    spinWordSums.column M false u j
  have right (j : Fin 2) : (fun g => dottedMap (M g) d j) ∈ spinWordSums M ℂ :=
    spinWordSums.column M true d j
  exact spinWordSums.action M
    (spinWordSums.action M (spinWordSums.powers M (left 0) (m-i.1.val))
      (spinWordSums.powers M (left 1) i.1.val))
    (spinWordSums.action M (spinWordSums.powers M (right 0) (n-i.2.val))
      (spinWordSums.powers M (right 1) i.2.val))

theorem spinWordSums.pure (m n : ℕ) (u d : WeylPair)
    (L : BiSpin m n →ₗ[ℂ] V) :
    (fun g => L (spinPairPower m n (M g u) (dottedMap (M g) d))) ∈ spinWordSums M V := by
  let b := Pi.basisFun ℂ (Fin (m+1) × Fin (n+1))
  let z := fun g => spinPairPower m n (M g u) (dottedMap (M g) d)
  have e : (fun g => L (z g)) = ∑ i, fun g => z g i • L (b i) := by
    funext g
    rw [Finset.sum_apply]
    have h := congrArg L (b.sum_repr (z g))
    simp only [map_sum,map_smul,b,Pi.basisFun_repr] at h
    exact h.symm
  rw [show (fun g => L (spinPairPower m n (M g u) (dottedMap (M g) d))) = _ from e]
  refine Submodule.sum_mem _ fun i _ => spinWordSums.action M
    (spinWordSums.pair M m n u d i) ?_
  simpa only [spinMonomial,List.map_nil,List.prod_nil,one_smul]
    using spinWordSums.single M [] (L (b i))

theorem spinWordSums.slots (m n : ℕ)
    (A : G → Module.End ℂ V) (L : BiSpin m n →ₗ[ℂ] V)
    (h : ∀ g u d, A g (L (spinPairPower m n u d)) =
      L (spinPairPower m n (M g u) (dottedMap (M g) d))) (x : BiSpin m n) :
    (fun g => A g (L x)) ∈ spinWordSums M V := by
  have e : x ∈ Submodule.span ℂ (range fun v : WeylPair × WeylPair =>
      spinPairPower m n v.1 v.2) := by rw [spinPair_span]; trivial
  induction e using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    simp only [h]
    exact spinWordSums.pure M m n a.1 a.2 L
  | zero =>
    simp only [map_zero]
    exact (spinWordSums M V).zero_mem
  | add _ _ _ _ e f =>
    simp only [map_add]
    exact (spinWordSums M V).add_mem e f
  | smul c _ _ e =>
    simp only [map_smul]
    exact (spinWordSums M V).smul_mem c e

#print axioms XuGap.NativeSchwartz.spinWordSums.pair
#print axioms XuGap.NativeSchwartz.spinWordSums.pure
#print axioms XuGap.NativeSchwartz.spinWordSums.slots
end XuGap.NativeSchwartz
