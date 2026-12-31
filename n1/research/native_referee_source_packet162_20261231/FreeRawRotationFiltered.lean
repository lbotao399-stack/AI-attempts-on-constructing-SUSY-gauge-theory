import RadialFilteredInvariant

/-! Concrete raw rotation preserves literal field weights and constant
colour invariance. The tensor row composition is entirely finite;
complex classical-ideal stability uses the separately proved SU2 density. -/
noncomputable section
open scoped BigOperators
open LatticeGap Matrix GoT
open XuGap.ActualFiniteSU2OverlapU01
open LinearJets.RadialRaw
namespace LinearJets.RadialGaussian

theorem rotateFactor_count (A B : SL2) (p : Factor) :
    rotateFactor A B p ∈ countDim p.1.weight 1 := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · apply Submodule.sum_mem
    intro v hv
    apply Submodule.sum_mem
    intro ρ' hρ
    apply Submodule.sum_mem
    intro σ' hσ
    apply Submodule.smul_mem
    rw [←LatticeDag.Symmetry.word_one]
    apply countDim_word
    · simp [wordWeight,Letter.weight,List.length_ofFn]
    · simp
  · apply Submodule.sum_mem
    intro v hv
    apply Submodule.sum_mem
    intro β hβ
    apply Submodule.smul_mem
    rw [←LatticeDag.Symmetry.word_one]
    apply countDim_word
    · simp [wordWeight,Letter.weight,List.length_ofFn]
    · simp

theorem rotate_word_count (A B : SL2) (l : List Factor) :
    rotateRaw A B (word l) ∈ countDim (wordWeight l) l.length := by
  induction l with
  | nil => simpa [LatticeDag.Symmetry.word_nil] using countDim_word [] (n:=0) (k:=0) le_rfl le_rfl
  | cons p l ih =>
    rw [LatticeDag.Symmetry.word_cons,map_mul]
    simp only [rotateRaw,FreeAlgebra.lift_ι_apply]
    simpa [wordWeight,List.length_cons,Nat.add_comm] using countDim_mul (rotateFactor_count A B p) ih

theorem rotate_count (A B : SL2) {n k : ℕ} {P : Raw} (hP : P ∈ countDim n k) :
    rotateRaw A B P ∈ countDim n k := by
  unfold countDim at hP
  induction hP using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨l,hw,hk,rfl⟩ := hx
    exact countDim_mono hw hk (rotate_word_count A B l)

theorem turn_rotate (u : SU2) (A B : SL2) : (turn u).comp (rotateRaw A B) = (rotateRaw A B).comp (turn u) := by
  apply FreeAlgebra.hom_ext
  funext p
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · simp only [AlgHom.comp_apply,rotateRaw,FreeAlgebra.lift_ι_apply,rotateFactor,map_sum,map_smul,turn,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b hb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v hv
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r hr
    apply Finset.sum_congr rfl; intro s hs
    rw [mul_comm]
  · simp only [AlgHom.comp_apply,rotateRaw,FreeAlgebra.lift_ι_apply,rotateFactor,map_sum,map_smul,turn,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b hb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v hv
    apply Finset.sum_congr rfl; intro β hβ
    rw [mul_comm]

theorem rotate_polyDim (A B : SL2) (n : ℕ) (P : Raw) (h : P ∈ polyDim n) : rotateRaw A B P ∈ polyDim n := by
  change P ∈ rawDim n ∧ ∀ u, turn u P=P at h
  change rotateRaw A B P ∈ rawDim n ∧ ∀ u, turn u (rotateRaw A B P)=rotateRaw A B P
  constructor
  · rw [←countDim_one] at h ⊢
    exact rotate_count A B h.1
  · intro u
    have t := DFunLike.congr_fun (turn_rotate u A B) P
    change turn u (rotateRaw A B P)=rotateRaw A B (turn u P) at t
    rw [t,h.2 u]

/-- Tensor-product row multiplication: arbitrary derivative count and
possibly different final row (spinor versus vector). -/
theorem tensor_row_mul {ι : Type*} [Fintype ι] {D : ι→Type*} [∀ i,Fintype (D i)]
    (M N : ∀ i, Matrix (D i) (D i) ℂ) (a c : ∀ i,D i) :
    ∑ b : ∀ i,D i, (∏ i, M i (a i) (b i))*(∏ i, N i (b i) (c i)) =
      ∏ i, (M i*N i) (a i) (c i) := by
  simp only [Matrix.mul_apply,Fintype.prod_sum,←Finset.prod_mul_distrib]

/-- Central (-1,-1) acts with exact original odd-field parity: each vector
row identity, each spin row minus identity. -/
theorem central_vector : vectorRow (-1) (-1)=1 := by
  ext μ ν
  simp [vectorRow,pointRotation,oldTm,tm,pauli,Matrix.one_apply]
  fin_cases μ <;> fin_cases ν <;>
    norm_num [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_sq]

theorem central_spin : spinRow (-1) (-1)=-(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [spinRow,Matrix.one_apply]

#print axioms LinearJets.RadialGaussian.rotate_polyDim
#print axioms LinearJets.RadialGaussian.tensor_row_mul
#print axioms LinearJets.RadialGaussian.central_vector
#print axioms LinearJets.RadialGaussian.central_spin
end LinearJets.RadialGaussian
