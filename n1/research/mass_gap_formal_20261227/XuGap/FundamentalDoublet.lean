import XuGap.GaugeCollar
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-!
# The fundamental doublet of the unit quaternions

This is the explicit continuous multiplicative bijection with the usual
determinant-one unitary matrices. Both the trace and the operator norm
of the plaquette defect are in the fundamental normalization.
-/

noncomputable section
open Matrix Complex
open scoped Quaternion Matrix.L2OpNorm ComplexConjugate
namespace XuGap

def spinDoublet (q : ℍ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re,q.imI⟩,⟨q.imJ,q.imK⟩; ⟨-q.imJ,q.imK⟩,⟨q.re,-q.imI⟩]

theorem spinDoublet_one : spinDoublet 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinDoublet, Matrix.one_apply, Complex.ext_iff]

theorem spinDoublet_sub (p q : ℍ) : spinDoublet (p - q) = spinDoublet p - spinDoublet q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinDoublet, Complex.ext_iff] <;> ring

theorem spinDoublet_mul (p q : ℍ) : spinDoublet (p * q) = spinDoublet p * spinDoublet q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinDoublet, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.mul_re,
      Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Complex.ext_iff] <;>
    constructor <;> ring

theorem spinDoublet_star (q : ℍ) : spinDoublet (star q) = star (spinDoublet q) := by
  apply Matrix.ext
  intro i j
  change spinDoublet (star q) i j = star (spinDoublet q j i)
  fin_cases i <;> fin_cases j <;> simp [spinDoublet, Complex.ext_iff, Complex.star_def]

theorem spinDoublet_det (q : ℍ) : (spinDoublet q).det = Complex.ofReal (Quaternion.normSq q) := by
  rw [det_fin_two, Quaternion.normSq_def']
  apply Complex.ext <;> simp [spinDoublet, sq] <;> ring

theorem spinDoublet_injective : Function.Injective spinDoublet := by
  intro p q h
  have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  exact Quaternion.ext p q (congrArg Complex.re ha) (congrArg Complex.im ha)
    (congrArg Complex.re hb) (congrArg Complex.im hb)

theorem spinDoublet_mem (u : GaugeSU) : spinDoublet u ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, spinDoublet_det,
    Quaternion.normSq_eq_norm_mul_self, gaugeUnitNorm, one_mul, Complex.ofReal_one]
  constructor
  · rw [unitaryGroup, unitary.mem_iff, ← spinDoublet_star, ← spinDoublet_mul, ← spinDoublet_mul,
      unitary.star_mul_self_of_mem u.prop, unitary.mul_star_self_of_mem u.prop, spinDoublet_one]
    exact ⟨rfl,rfl⟩
  · rfl

theorem spinDoublet_norm (q : ℍ) : ‖spinDoublet q‖ = ‖q‖ := by
  have hz : star (spinDoublet q) * spinDoublet q = Quaternion.normSq q •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← spinDoublet_star, ← spinDoublet_mul, Quaternion.star_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinDoublet, Matrix.one_apply, Complex.ext_iff]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, ← CStarRing.norm_star_mul_self, hz, norm_smul, norm_one, mul_one,
    Quaternion.normSq_eq_norm_mul_self, Real.norm_of_nonneg (by positivity), sq]

theorem spinDoublet_isometry : Isometry spinDoublet := by
  apply Isometry.of_dist_eq
  intro p q
  rw [dist_eq_norm, ← spinDoublet_sub, spinDoublet_norm, dist_eq_norm]

theorem spinDoublet_trace (u : GaugeSU) :
    (spinDoublet u).trace = (doubletTrace u : ℂ) := by
  apply Complex.ext <;> simp [spinDoublet, Matrix.trace, Fin.sum_univ_two, doubletTrace]
  ring

theorem spinDoublet_defect (u : GaugeSU) :
    ‖spinDoublet u - 1‖ ^ 2 = 2 - doubletTrace u := by
  rw [← spinDoublet_one, ← spinDoublet_sub, spinDoublet_norm, doubletTrace_defect]

theorem spinDoublet_onto (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ u : GaugeSU, spinDoublet u = A := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.mp hA
  have hi : star A = adjugate A := by
    calc
      _ = star A * (A * adjugate A) := by rw [mul_adjugate, hd, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, unitary.star_mul_self_of_mem hu, one_mul]
  rw [adjugate_fin_two] at hi
  have h₀ : star (A 0 0) = A 1 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hi
  have h₁ : star (A 0 1) = -A 1 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hi
  let q : ℍ := ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩
  have he : spinDoublet q = A := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [q, spinDoublet, ← h₀, show A 1 0 = -star (A 0 1) by rw [h₁, neg_neg],
        Complex.star_def, Complex.ext_iff]
  have hq : Quaternion.normSq q = 1 := by
    apply Complex.ofReal_injective
    rw [← spinDoublet_det, he, hd, Complex.ofReal_one]
  have hm : q ∈ unitary ℍ := by
    rw [unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hq, Quaternion.coe_one]
    exact ⟨rfl, rfl⟩
  exact ⟨⟨q,hm⟩, he⟩

theorem spinDoublet_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ∈ specialUnitaryGroup (Fin 2) ℂ ↔ ∃! u : GaugeSU, spinDoublet u = A := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := spinDoublet_onto A h
    exact ⟨u, hu, fun v hv => Subtype.ext (spinDoublet_injective (hv.trans hu.symm))⟩
  · rintro ⟨u,rfl,_⟩
    exact spinDoublet_mem u

end XuGap

#print axioms XuGap.spinDoublet_one
#print axioms XuGap.spinDoublet_sub
#print axioms XuGap.spinDoublet_mul
#print axioms XuGap.spinDoublet_star
#print axioms XuGap.spinDoublet_det
#print axioms XuGap.spinDoublet_injective
#print axioms XuGap.spinDoublet_mem
#print axioms XuGap.spinDoublet_norm
#print axioms XuGap.spinDoublet_isometry
#print axioms XuGap.spinDoublet_trace
#print axioms XuGap.spinDoublet_defect
#print axioms XuGap.spinDoublet_onto
#print axioms XuGap.spinDoublet_iff
