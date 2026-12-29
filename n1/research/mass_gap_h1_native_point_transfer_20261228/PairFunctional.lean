import XuGap.ContinuumGap

/-! Binomially weighted evaluations separate all slots, including the boundary slots of a scalar factor. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {m n : ℕ}
def pairFunctional (m n : ℕ) (z : ℂ) : BiSpin m n →ₗ[ℂ] ℂ where
  toFun x := spinPolynomial
    (fun i j => (m.choose i.val : ℂ) * (n.choose j.val : ℂ) * x (i,j)) z (conj z)
  map_add' x y := by simp [spinPolynomial,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [spinPolynomial,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem pair_detect {x : BiSpin m n} (h : ∀ z, pairFunctional m n z x = 0) : x = 0 := by
  ext ⟨i,j⟩
  have e := spin_coefficients (c := fun a : Fin (m+1) => fun b : Fin (n+1) =>
    (m.choose a.val : ℂ) * (n.choose b.val : ℂ) * x (a,b)) isOpen_univ
    univ_nonempty (fun z _ => h z) i j
  have p : (m.choose i.val : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : i.val ≤ m)).ne'
  have q : (n.choose j.val : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : j.val ≤ n)).ne'
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero p q)

theorem line_evaluate (m : ℕ) (z : ℂ) (u : WeylPair) :
    (u 0 + z*u 1)^m = ∑ i : Fin (m+1), (m.choose i.val : ℂ) *
        spinPower m u i * z^i.val := by
  rw [add_comm,add_pow,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [spinPower,mul_pow]
  ring

theorem pair_pure (m n : ℕ) (z : ℂ) (u d : WeylPair) :
    pairFunctional m n z (spinPairPower m n u d) =
      (u 0 + z*u 1)^m * (d 0 + conj z*d 1)^n := by
  rw [line_evaluate m,line_evaluate n,Finset.sum_mul_sum]
  simp only [pairFunctional,LinearMap.coe_mk,AddHom.coe_mk,spinPolynomial,spinPairPower]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

#print axioms XuGap.NativeSchwartz.pairFunctional
#print axioms XuGap.NativeSchwartz.pair_detect
#print axioms XuGap.NativeSchwartz.line_evaluate
#print axioms XuGap.NativeSchwartz.pair_pure
end XuGap.NativeSchwartz
