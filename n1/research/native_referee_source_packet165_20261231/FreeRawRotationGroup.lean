import FreeRawRotationPoly

/-! The literal tensor rotation group law. Fixed derivative count prevents
transporting different Fin types in the composition. Row conventions are
inverse on labels, so the row for the inner map multiplies the outer row. -/
noncomputable section
open scoped BigOperators Matrix
open LatticeGap GoT Matrix Complex
namespace LinearJets.RadialGaussian

def readTm (μ : Fin 4) (M : M2) : ℂ := (1/2:ℂ)*Matrix.trace ((oldTm μ)ᴴ*M)

theorem oldBasisExpand (M : M2) : ∑ μ : Fin 4, readTm μ M • oldTm μ = M := by
  -- Four literal old coordinate rows, exact symbolic checked in
  -- check_free_rotation_symbolic_full.py; no numerical matrix samples.
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [readTm,oldTm,tm,pauli,Fin.sum_univ_four,Matrix.trace_fin_two,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.add_apply] <;> norm_num [Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem readTm_sum (μ : Fin 4) {ι : Type*} [Fintype ι] (c : ι→ℂ) (M : ι→M2) :
    readTm μ (∑ i, c i • M i) = ∑ i, c i*readTm μ (M i) := by
  simp [readTm,Matrix.mul_sum,mul_smul_comm,Matrix.trace_sum,Matrix.trace_smul,Finset.mul_sum,mul_comm,mul_left_comm]

theorem pointRotation_mul (A B C D : SL2) :
    pointRotation (A*C) (B*D)=pointRotation A B*pointRotation C D := by
  ext μ ν
  change readTm μ ((A.1*C.1)*oldTm ν*(B.1*D.1)ᵀ) =
    ∑ i : Fin 4, readTm μ (A.1*oldTm i*B.1ᵀ)*readTm i (C.1*oldTm ν*D.1ᵀ)
  rw [Matrix.transpose_mul]
  have e : (A.1*C.1)*oldTm ν*(D.1ᵀ*B.1ᵀ)=A.1*(C.1*oldTm ν*D.1ᵀ)*B.1ᵀ := by simp [mul_assoc]
  rw [e,←oldBasisExpand (C.1*oldTm ν*D.1ᵀ)]
  simp only [Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,readTm_sum]
  apply Finset.sum_congr rfl
  intro i hi; exact mul_comm _ _

theorem vectorRow_mul (A B C D : SL2) : vectorRow (A*C) (B*D)=vectorRow C D*vectorRow A B := by
  unfold vectorRow
  rw [mul_inv_rev,mul_inv_rev,pointRotation_mul]

theorem spinRow_mul (A B C D : SL2) : spinRow (A*C) (B*D)=spinRow C D*spinRow A B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinRow,mul_inv_rev,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_four,Fin.sum_univ_two,mul_comm]

theorem vectorRow_one : vectorRow 1 1=1 := by
  ext μ ν
  simp [vectorRow,pointRotation,oldTm,tm,pauli,Matrix.one_apply]
  fin_cases μ <;> fin_cases ν <;> norm_num [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_sq]

theorem spinRow_one : spinRow 1 1=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinRow,Matrix.one_apply]

/-- Uniform finite tensor row for a fixed set of slots. -/
def applyTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι→Matrix (Fin 4) (Fin 4) ℂ) (f : (ι→Fin 4)→Raw) (a : ι→Fin 4) : Raw :=
  ∑ b : ι→Fin 4, (∏ i, M i (a i) (b i)) • f b

theorem applyTensor_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : ι→Matrix (Fin 4) (Fin 4) ℂ) (f : (ι→Fin 4)→Raw) (a : ι→Fin 4) :
    applyTensor M (applyTensor N f) a=applyTensor (fun i => M i*N i) f a := by
  unfold applyTensor
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [←Finset.sum_smul]
  congr 1
  exact tensor_row_mul M N a b

theorem applyTensor_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι→Fin 4)→Raw) (a : ι→Fin 4) : applyTensor (fun _ => 1) f a=f a := by
  classical
  have e (b : ι→Fin 4) : (∏ i, (1:Matrix (Fin 4) (Fin 4) ℂ) (a i) (b i)) = if a=b then 1 else 0 := by
    by_cases h : a=b
    · subst b; simp
    · obtain ⟨i,hi⟩ : ∃ i, a i≠b i := by by_contra! q; exact h (funext q)
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp [applyTensor,e]

/-- Curvature and odd field fixed-slot dictionaries. The slot index type
includes derivative positions followed by curvature/spin positions. -/
def CurvSlots (n : ℕ) := Fin n ⊕ Fin 2
def OddSlots (n : ℕ) := Fin n ⊕ Unit

def curvGen (n : ℕ) (c : Fin 3) (v : CurvSlots n→Fin 4) : Raw :=
  FreeAlgebra.ι ℂ (.curv (List.ofFn (fun i => v (Sum.inl i))) (v (Sum.inr 0)) (v (Sum.inr 1)),c)
def oddGen (n : ℕ) (c : Fin 3) (v : OddSlots n→Fin 4) : Raw :=
  FreeAlgebra.ι ℂ (.gluino (List.ofFn (fun i => v (Sum.inl i))) (v (Sum.inr ())),c)

def oddRows (A B : SL2) (n : ℕ) : OddSlots n→Matrix (Fin 4) (Fin 4) ℂ :=
  Sum.elim (fun _ => vectorRow A B) (fun _ => spinRow A B)

/-- Exact identification of the fixed-slot contraction with rotateRaw's
literal nested finite sums; only sum/function equivalence and List.ofFn_get.
In the actual upstream replay these sum reindex tactics may need API repair. -/
theorem rotate_curvGen (A B : SL2) (n : ℕ) (c : Fin 3) (v : CurvSlots n→Fin 4) :
    rotateRaw A B (curvGen n c v)=applyTensor (fun _ => vectorRow A B) (curvGen n c) v := by
  classical
  simp only [curvGen,rotateRaw,FreeAlgebra.lift_ι_apply,rotateFactor,derivativeWeight,List.length_ofFn,List.get_ofFn]
  unfold applyTensor
  rw [←Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin 2) (Fin 4))]
  simp only [Fintype.sum_prod_type,Fintype.prod_sum_type,Fin.prod_univ_two]
  -- identify the two curvature slots with their independent Fin4 indices
  rw [Fintype.sum_equiv (Equiv.piFinTwo (fun _ => Fin 4))]
  simp [Fintype.sum_prod_type,mul_assoc,curvGen]

theorem rotate_oddGen (A B : SL2) (n : ℕ) (c : Fin 3) (v : OddSlots n→Fin 4) :
    rotateRaw A B (oddGen n c v)=applyTensor (oddRows A B n) (oddGen n c) v := by
  classical
  simp only [oddGen,rotateRaw,FreeAlgebra.lift_ι_apply,rotateFactor,derivativeWeight,List.length_ofFn,List.get_ofFn]
  unfold applyTensor
  rw [←Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin n) Unit (Fin 4))]
  simp [Fintype.sum_prod_type,Fintype.prod_sum_type,oddRows,oddGen]

theorem map_applyTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Raw→ₗ[ℂ] Raw) (M : ι→Matrix (Fin 4) (Fin 4) ℂ)
    (f : (ι→Fin 4)→Raw) (a : ι→Fin 4) :
    L (applyTensor M f a)=applyTensor M (fun b => L (f b)) a := by
  simp [applyTensor,map_sum,map_smul]

theorem rotate_curv_comp (A B C D : SL2) (n : ℕ) (c : Fin 3) (v : CurvSlots n→Fin 4) :
    rotateRaw A B (rotateRaw C D (curvGen n c v)) = rotateRaw (A*C) (B*D) (curvGen n c v) := by
  rw [rotate_curvGen C D,rotate_curvGen (A*C) (B*D)]
  change (rotateRaw A B).toLinearMap (applyTensor (fun _ => vectorRow C D) (curvGen n c) v)=_
  rw [map_applyTensor]
  simp only [AlgHom.toLinearMap_apply,rotate_curvGen A B]
  rw [applyTensor_mul,vectorRow_mul]

theorem rotate_odd_comp (A B C D : SL2) (n : ℕ) (c : Fin 3) (v : OddSlots n→Fin 4) :
    rotateRaw A B (rotateRaw C D (oddGen n c v)) = rotateRaw (A*C) (B*D) (oddGen n c v) := by
  rw [rotate_oddGen C D,rotate_oddGen (A*C) (B*D)]
  change (rotateRaw A B).toLinearMap (applyTensor (oddRows C D n) (oddGen n c) v)=_
  rw [map_applyTensor]
  simp only [AlgHom.toLinearMap_apply,rotate_oddGen A B]
  rw [applyTensor_mul]
  congr 1
  funext i
  cases i <;> simp [oddRows,vectorRow_mul,spinRow_mul]

theorem rotateRaw_comp (A B C D : SL2) : (rotateRaw A B).comp (rotateRaw C D)=rotateRaw (A*C) (B*D) := by
  apply FreeAlgebra.hom_ext
  funext p
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · let v : CurvSlots ds.length→Fin 4 := Sum.elim ds.get (fun i => ![ρ,σ] i)
    have h : curvGen ds.length a v = FreeAlgebra.ι ℂ (.curv ds ρ σ,a) := by simp [curvGen,v,List.ofFn_get]
    simpa only [AlgHom.comp_apply,h] using rotate_curv_comp A B C D ds.length a v
  · let v : OddSlots ds.length→Fin 4 := Sum.elim ds.get (fun _ => α)
    have h : oddGen ds.length a v = FreeAlgebra.ι ℂ (.gluino ds α,a) := by simp [oddGen,v,List.ofFn_get]
    simpa only [AlgHom.comp_apply,h] using rotate_odd_comp A B C D ds.length a v

theorem rotateRaw_one : rotateRaw 1 1 = AlgHom.id ℂ Raw := by
  apply FreeAlgebra.hom_ext
  funext p
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · let v : CurvSlots ds.length→Fin 4 := Sum.elim ds.get (fun i => ![ρ,σ] i)
    have h : curvGen ds.length a v = FreeAlgebra.ι ℂ (.curv ds ρ σ,a) := by simp [curvGen,v,List.ofFn_get]
    rw [←h,rotate_curvGen,vectorRow_one,applyTensor_one]
    rfl
  · let v : OddSlots ds.length→Fin 4 := Sum.elim ds.get (fun _ => α)
    have h : oddGen ds.length a v = FreeAlgebra.ι ℂ (.gluino ds α,a) := by simp [oddGen,v,List.ofFn_get]
    rw [←h,rotate_oddGen]
    have e : oddRows 1 1 ds.length = fun _ => 1 := by
      funext i; cases i <;> simp [oddRows,vectorRow_one,spinRow_one]
    rw [e,applyTensor_one]; rfl

/-- The old central rotation acts by -1 only on the final spinor
slot, and by +1 on all derivative/curvature vector slots. -/
theorem central_oddTensor (n : ℕ) (f : (OddSlots n→Fin 4)→Raw) (a : OddSlots n→Fin 4) :
    applyTensor (oddRows (-1) (-1) n) f a = -f a := by
  classical
  have e (b : OddSlots n→Fin 4) :
      (∏ i, oddRows (-1) (-1) n i (a i) (b i)) = -(if a=b then 1 else 0 : ℂ) := by
    rw [Fintype.prod_sum_type]
    simp only [oddRows,Sum.elim_inl,Sum.elim_inr,central_vector,central_spin,
      Fintype.prod_unique,Matrix.neg_apply]
    rw [mul_neg]
    congr 1
    by_cases h : a=b
    · subst b; simp
    · obtain ⟨i,hi⟩ : ∃ i, a i≠b i := by by_contra! q; exact h (funext q)
      rw [if_neg h]
      cases i with
      | inl j =>
        have t : (∏ i : Fin n, (1:Matrix (Fin 4) (Fin 4) ℂ) (a (Sum.inl i)) (b (Sum.inl i)))=0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hi])
        rw [t,zero_mul]
      | inr j => cases j; simp [hi]
  simp only [applyTensor,e,neg_smul,Finset.sum_neg_distrib]
  simp

theorem rotateRaw_par : rotateRaw (-1) (-1)=LatticeDag.Symmetry.par := by
  apply FreeAlgebra.hom_ext
  funext p
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · let v : CurvSlots ds.length→Fin 4 := Sum.elim ds.get (fun i => ![ρ,σ] i)
    have h : curvGen ds.length a v = FreeAlgebra.ι ℂ (.curv ds ρ σ,a) := by simp [curvGen,v,List.ofFn_get]
    rw [←h,rotate_curvGen,central_vector,applyTensor_one,h,LatticeDag.Symmetry.par_ι]
    simp [LatticeDag.Exchange.isGluino]
  · let v : OddSlots ds.length→Fin 4 := Sum.elim ds.get (fun _ => α)
    have h : oddGen ds.length a v = FreeAlgebra.ι ℂ (.gluino ds α,a) := by simp [oddGen,v,List.ofFn_get]
    rw [←h,rotate_oddGen,central_oddTensor,h,LatticeDag.Symmetry.par_ι]
    simp [LatticeDag.Exchange.isGluino]

#print axioms LinearJets.RadialGaussian.pointRotation_mul
#print axioms LinearJets.RadialGaussian.vectorRow_mul
#print axioms LinearJets.RadialGaussian.spinRow_mul
#print axioms LinearJets.RadialGaussian.applyTensor_mul
#print axioms LinearJets.RadialGaussian.rotate_curvGen
#print axioms LinearJets.RadialGaussian.rotate_oddGen
#print axioms LinearJets.RadialGaussian.rotateRaw_comp
#print axioms LinearJets.RadialGaussian.rotateRaw_one
#print axioms LinearJets.RadialGaussian.rotateRaw_par
end LinearJets.RadialGaussian
