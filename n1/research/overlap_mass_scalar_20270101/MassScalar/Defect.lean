import MassScalar.Trace
import LatticeDag.Split.Charges.Halves

/-! All unbarred charges kill the discrepancy from the vector law. Reflection gives the barred charges without imposing covariance on R. -/

noncomputable section

open Filter Topology Set Function
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.NameList LatticeDag.Action
namespace MassScalar

variable {T : Theory}

theorem cancel_spin {M : Type*} [AddCommGroup M] [Module ℂ M] (A : SL2) (x : Fin 2 → M)
    (h : ∀ i, ∑ a, (A⁻¹).1 i a • x a = 0) (i : Fin 2) : x i = 0 := by
  have t : A.1 * (A⁻¹).1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change (A * A⁻¹).1 = _
    rw [mul_inv_cancel]
    rfl
  have q : ∑ j, A.1 i j • ∑ a, (A⁻¹).1 j a • x a = 0 := by simp only [h, smul_zero, Finset.sum_const_zero]
  simp only [Finset.smul_sum, smul_smul] at q
  rw [Finset.sum_comm] at q
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, t] at q
  simpa [Matrix.one_apply] using q

def defect (T : Theory) (A B : SL2) (j k : Fin 2) : T.L :=
  T.rot (A,B) (T.bi T.R j k) -
    ∑ b, ∑ c, ((A⁻¹).1 j b * (B⁻¹).1 k c) • T.bi T.R b c

theorem killed (cs : CurrentSpinT T) (cv : CurrentVariationsT T) (sp : ChargeSpinT T)
    (A B : SL2) (j k i) : T.δ i (defect T A B j k) = 0 := by
  refine cancel_spin A (fun a => T.δ a (defect T A B j k)) (fun b => ?_) i
  simp only [defect, map_sub, smul_sub, Finset.sum_sub_distrib]
  rw [← sp.spin, transport cs cv]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, sub_self]

theorem adjoint_defect (m : MirrorT T)
    (r : ∀ (A B : SL2) V, T.star (T.rot (conjM B, conjM A) V) = T.rot (A,B) (T.star V))
    (A B : SL2) (j k) :
    T.star (defect T (conjM B) (conjM A) k j) = defect T A B j k := by
  simp only [defect, map_sub, r, star_bi m.R, map_sum, LinearMap.map_smulₛₗ, map_mul, conjM_inv]
  rw [Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm])

theorem killed_bar (cs : CurrentSpinT T) (cv : CurrentVariationsT T) (sp : ChargeSpinT T)
    (m : MirrorT T) (sv : ∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V)))
    (r : ∀ (A B : SL2) V, T.star (T.rot (conjM B, conjM A) V) = T.rot (A,B) (T.star V))
    (A B : SL2) (j k i) : T.δb i (defect T A B j k) = 0 := by
  rw [← adjoint_defect m r]
  have e := sv i (T.par (defect T (conjM B) (conjM A) k j))
  rw [LatticeDag.Xi.par_par] at e
  have z := par_δ sp i (defect T (conjM B) (conjM A) k j)
  rw [killed cs cv sp, map_zero, eq_neg_iff_add_eq_zero, zero_add] at z
  rw [← e, z, map_zero]

end MassScalar

#print axioms MassScalar.cancel_spin
#print axioms MassScalar.killed
#print axioms MassScalar.adjoint_defect
#print axioms MassScalar.killed_bar
