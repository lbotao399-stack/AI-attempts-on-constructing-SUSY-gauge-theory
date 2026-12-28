import PairedBlock

/-!
# Positivity for any number of occupied pairs
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Filter Topology
variable {m : ℕ}

abbrev Lines (m : ℕ) := Fin m × Fin 2
abbrev Square (m : ℕ) := Matrix (Lines m) (Lines m) ℂ

def pairShape (D : Square m) : Prop :=
  ∀ i j : Fin m, paired (D.submatrix (Prod.mk i) (Prod.mk j))

theorem schur_paired {A : Block} {B : Matrix (Fin 2) (Lines m) ℂ}
    {C : Matrix (Lines m) (Fin 2) ℂ} {D : Square m}
    (ha : paired A) (hb : ∀ j, paired (B.submatrix id (Prod.mk j)))
    (hc : ∀ i, paired (C.submatrix (Prod.mk i) id)) (hd : pairShape D) :
    pairShape (D-C*A⁻¹*B) := by
  intro i j
  refine paired_sub (hd i j) (paired_mul (paired_mul (hc i) (paired_inv ha)) (hb j))

theorem paired_step (ih : ∀ D : Square m, pairShape D → D.det = (‖D.det‖:ℂ))
    (A : Block) (B : Matrix (Fin 2) (Lines m) ℂ)
    (C : Matrix (Lines m) (Fin 2) ℂ) (D : Square m)
    (ha : paired A) (hb : ∀ j, paired (B.submatrix id (Prod.mk j)))
    (hc : ∀ i, paired (C.submatrix (Prod.mk i) id)) (hd : pairShape D) :
    (fromBlocks A B C D).det = (‖(fromBlocks A B C D).det‖:ℂ) := by
  have good (P : Block) (hp : paired P) (unit : P.det ≠ 0) :
      (fromBlocks P B C D).det = (‖(fromBlocks P B C D).det‖:ℂ) := by
    letI := Matrix.invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr unit)
    rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv,norm_mul,Complex.ofReal_mul]
    exact congrArg₂ (· * ·) (paired_sign hp) (ih _ (schur_paired hp hb hc hd))
  by_cases unit : A.det ≠ 0
  · exact good A ha unit
  have he := paired_null ha (not_ne_iff.mp unit)
  subst A
  let f := fun t : ℝ => (fromBlocks ((t:ℂ) • (1:Block)) B C D).det
  have cont : Continuous f :=
    (Continuous.matrix_fromBlocks (Complex.continuous_ofReal.smul continuous_const)
      continuous_const continuous_const continuous_const).matrix_det
  have h : f =ᶠ[𝓝[>] (0:ℝ)] (fun t => (‖f t‖:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have p : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne'
    exact good _ (paired_scalar t) (by simp [Matrix.det_smul,p])
  have e := tendsto_nhds_unique ((cont.continuousWithinAt.tendsto :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0))).congr' h)
    ((Complex.continuous_ofReal.comp cont.norm).continuousWithinAt.tendsto)
  simpa [f] using e

def splitLines (m : ℕ) : Fin 2 ⊕ Lines m ≃ Lines (m+1) where
  toFun
    | .inl i => (0,i)
    | .inr p => (p.1.succ,p.2)
  invFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i,p.2)) p.1
  left_inv := by
    rintro (i | ⟨j,i⟩) <;> simp
  right_inv := by
    rintro ⟨i,j⟩
    cases i using Fin.cases <;> simp

theorem paired_orientation (T : Square m) (ht : pairShape T) : T.det = (‖T.det‖:ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let f := fun p : Lines m => (p.1.succ,p.2)
    let z := Prod.mk (0 : Fin (m+1)) (β := Fin 2)
    have eq : T.submatrix (splitLines m) (splitLines m) =
        fromBlocks (T.submatrix z z) (T.submatrix z f) (T.submatrix f z) (T.submatrix f f) := by
      ext (i|i) (j|j) <;> rfl
    rw [← det_submatrix_equiv_self (splitLines m),eq]
    exact paired_step ih _ _ _ _ (ht 0 0) (fun j => ht 0 j.succ)
      (fun i => ht i.succ 0) (fun i j => ht i.succ j.succ)

theorem ordered_sign {d : ℕ} (D : Matrix (Fin d) (Fin d) ℂ) (e : Lines m ≃ Fin d)
    (h : pairShape (D.submatrix e e)) : D.det = (‖D.det‖:ℂ) := by
  simpa only [det_submatrix_equiv_self] using paired_orientation _ h

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.schur_paired
#print axioms XuGap.MagneticGrid.paired_step
#print axioms XuGap.MagneticGrid.paired_orientation
#print axioms XuGap.MagneticGrid.ordered_sign
