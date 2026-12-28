import XuGap.OverlapInverse

/-!
# Entrywise conjugation and changes of unitary basis for the sign

Both operations are real star algebra maps, so they preserve the
continuous functional calculus without a choice of eigenbasis.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
namespace XuGap

variable {S : Type*}

theorem barBlock_add (A B : CBlock S) :
    barBlock (A + B) = barBlock A + barBlock B := by
  ext i j
  simp only [barBlock, Matrix.map_apply, Matrix.add_apply, map_add]

theorem barBlock_sub (A B : CBlock S) :
    barBlock (A - B) = barBlock A - barBlock B := by
  ext i j
  simp only [barBlock, Matrix.map_apply, Matrix.sub_apply, map_sub]

theorem barBlock_neg (A : CBlock S) :
    barBlock (-A) = -barBlock A := by
  ext i j
  simp only [barBlock, Matrix.map_apply, Matrix.neg_apply, map_neg]

theorem barBlock_real (t : ℝ) (A : CBlock S) :
    barBlock (t • A) = t • barBlock A := by
  ext i j
  simp only [barBlock, Matrix.map_apply, Matrix.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal]

theorem barBlock_continuous : Continuous (barBlock (S := S)) := by
  apply continuous_matrix
  intro i j
  exact continuous_star.comp ((continuous_apply j).comp (continuous_apply i))

variable [Fintype S] [DecidableEq S]

def barMap : CBlock S →⋆ₐ[ℝ] CBlock S where
  toFun := barBlock
  map_mul' := barBlock_mul
  map_add' := barBlock_add
  map_zero' := by ext i j; simp [barBlock]
  map_one' := barBlock_one
  commutes' t := by rw [Algebra.algebraMap_eq_smul_one, barBlock_real, barBlock_one]
  map_star' := barBlock_star

def unitaryChange (Q : unitary (CBlock S)) : CBlock S →⋆ₐ[ℝ] CBlock S where
  toFun A := (Q : CBlock S) * A * star (Q : CBlock S)
  map_mul' A B := by
    rw [mul_assoc _ _ ((Q : CBlock S) * B * _), ← mul_assoc (star (Q : CBlock S)) _ _,
      ← mul_assoc (star (Q : CBlock S)) _ _, unitary.star_mul_self_of_mem Q.prop, one_mul]
    simp only [mul_assoc]
  map_add' A B := by rw [mul_add, add_mul]
  map_zero' := by rw [mul_zero, zero_mul]
  map_one' := by rw [mul_one, unitary.mul_star_self_of_mem Q.prop]
  commutes' t := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one,
      Algebra.smul_mul_assoc, unitary.mul_star_self_of_mem Q.prop]
  map_star' A := by simp only [StarMul.star_mul, star_star, mul_assoc]

theorem unitaryChange_continuous (Q : unitary (CBlock S)) : Continuous (unitaryChange Q) :=
  (continuous_const.mul continuous_id).mul continuous_const

theorem polarSign_map (φ : CBlock S →⋆ₐ[ℝ] CBlock S) (hφ : Continuous φ)
    (A : CBlock S) (ha : IsSelfAdjoint A) : φ (polarSign A) = polarSign (φ A) := by
  have hb : IsSelfAdjoint (φ A) := by
    rw [isSelfAdjoint_iff, ← map_star, ha.star_eq]
  exact φ.map_cfc plateauSign A plateauSign_continuous.continuousOn hφ ha hb

theorem polarSign_bar (A : CBlock S) (ha : IsSelfAdjoint A) :
    barBlock (polarSign A) = polarSign (barBlock A) :=
  polarSign_map barMap barBlock_continuous A ha

theorem polarSign_intertwine {A B Q : CBlock S} (hq : Q ∈ unitary _)
    (hb : IsSelfAdjoint B) (h : A * Q = Q * B) :
    polarSign A * Q = Q * polarSign B := by
  let u : unitary (CBlock S) := ⟨Q,hq⟩
  have ha : unitaryChange u B = A := by
    change Q * B * star Q = _
    rw [← h, mul_assoc, unitary.mul_star_self_of_mem hq, mul_one]
  rw [← ha, ← polarSign_map (unitaryChange u) (unitaryChange_continuous u) B hb]
  change Q * polarSign B * star Q * Q = _
  rw [mul_assoc, unitary.star_mul_self_of_mem hq, mul_one]

theorem polarSign_formula (A : CBlock S)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ A → 1 / 2 ≤ r ^ 2) :
    polarSign A = cfc (fun r : ℝ => if 0 < r then 1 else -1) A := by
  apply cfc_congr
  intro t ht
  change plateauSign t = if 0 < t then 1 else -1
  rw [plateauSign_formula (h ht)]
  by_cases hp : 0 < t
  · rw [if_pos hp, abs_of_pos hp, div_self hp.ne']
  · have hn : t < 0 := lt_of_le_of_ne (not_lt.mp hp)
      (by intro he; have := h ht; rw [he] at this; norm_num at this)
    rw [if_neg hp, abs_of_neg hn, div_neg, div_self hn.ne]

end XuGap

#print axioms XuGap.barBlock_add
#print axioms XuGap.barBlock_sub
#print axioms XuGap.barBlock_neg
#print axioms XuGap.barBlock_real
#print axioms XuGap.barBlock_continuous
#print axioms XuGap.unitaryChange_continuous
#print axioms XuGap.polarSign_map
#print axioms XuGap.polarSign_bar
#print axioms XuGap.polarSign_intertwine
#print axioms XuGap.polarSign_formula
