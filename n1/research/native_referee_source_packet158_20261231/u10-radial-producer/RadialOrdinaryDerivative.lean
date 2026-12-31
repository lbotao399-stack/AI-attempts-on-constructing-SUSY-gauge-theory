import RadialFilteredInvariant

/-! The concrete ordinary derivative on Raw preserves the filtered color
invariants. Translation of unrestricted smooth ordinary jets, not free
field equations or radial gauge, will supply ordinaryZero separately. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace LinearJets.RadialRaw

def deltaWord (μ : Fin 4) : List Factor → Raw
  | [] => 0
  | p::l => FreeAlgebra.ι ℂ (derivativeFactor μ p)*word l + FreeAlgebra.ι ℂ p*deltaWord μ l

theorem deltaWord_eq (μ : Fin 4) (l : List Factor) : deltaWord μ l = derivativeWord μ l := by
  induction l with
  | nil => simp [deltaWord,derivativeWord]
  | cons p l ih =>
    rw [deltaWord,ih,derivativeWord,Fin.sum_univ_succ]
    simp only [List.length_cons,Fin.val_zero,List.take_zero,List.get_cons_zero,List.drop_succ_cons,
      List.nil_append,word_cons,List.get_cons_succ,List.take_succ_cons,Fin.val_succ]
    rw [←Finset.mul_sum]
    rfl

theorem derivative_word (μ : Fin 4) (l : List Factor) : derivativeRaw μ (word l) = deltaWord μ l := by
  rw [derivativeRaw,LinearMap.comp_apply,equiv_word,Finsupp.linearCombination_single,one_smul,deltaWord_eq]
  rfl

theorem delta_append (μ : Fin 4) (l m : List Factor) :
    deltaWord μ (l++m) = deltaWord μ l * word m + word l * deltaWord μ m := by
  induction l with
  | nil => simp [deltaWord,word_nil]
  | cons p l ih => simp only [deltaWord,List.cons_append,word_cons,word_append,ih,mul_add,add_mul,mul_assoc]; abel

theorem delta_mul (μ : Fin 4) (P Q : Raw) : derivativeRaw μ (P*Q) =
    derivativeRaw μ P*Q + P*derivativeRaw μ Q := by
  induction mem_word P using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [add_mul,map_add,hx,hy]; abel
  | smul c x _ hx => simp only [smul_mul_assoc,map_smul,hx,smul_add]
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    induction mem_word Q using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => simp only [mul_add,map_add,hx,hy,add_mul]; abel
    | smul c x _ hx => simp only [mul_smul_comm,map_smul,hx,smul_add]
    | mem x hx =>
      obtain ⟨m,rfl⟩ := hx
      rw [←word_append,derivative_word,derivative_word,derivative_word,delta_append]

theorem derivative_weight (μ : Fin 4) (p : Factor) : (derivativeFactor μ p).1.weight=p.1.weight+2 := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩ <;> simp [derivativeFactor,Letter.weight] <;> omega

theorem delta_count (μ : Fin 4) (l : List Factor) :
    deltaWord μ l ∈ countDim (wordWeight l+2) l.length := by
  induction l with
  | nil => simp [deltaWord]
  | cons p l ih =>
    have d := countDim_word [derivativeFactor μ p] (n:=p.1.weight+2) (k:=1) (by simp [wordWeight,derivative_weight]) (by simp)
    have a := countDim_word [p] (n:=p.1.weight) (k:=1) (by simp [wordWeight]) (by simp)
    have b := countDim_word l le_rfl le_rfl
    have t := countDim_mul d b
    have u := countDim_mul a ih
    simp only [word_one] at t u
    rw [deltaWord]
    exact Submodule.add_mem _ (by simpa [wordWeight,add_comm,add_left_comm,add_assoc] using t)
      (by simpa [wordWeight,add_comm,add_left_comm,add_assoc] using u)

theorem delta_raw_count (μ : Fin 4) {n k : ℕ} {P : Raw} (hP : P ∈ countDim n k) :
    derivativeRaw μ P ∈ countDim (n+2) k := by
  unfold countDim at hP
  induction hP using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨l,hw,hk,rfl⟩ := hx
    rw [derivative_word]
    exact countDim_mono (Nat.add_le_add_right hw 2) hk (delta_count μ l)

theorem delta_ι (μ : Fin 4) (p : Factor) : derivativeRaw μ (FreeAlgebra.ι ℂ p) = FreeAlgebra.ι ℂ (derivativeFactor μ p) := by
  rw [←word_one,derivative_word,deltaWord]; simp [deltaWord,word_nil]

theorem turn_delta (u : SU2) (μ : Fin 4) (P : Raw) :
    turn u (derivativeRaw μ P) = derivativeRaw μ (turn u P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp [Algebra.algebraMap_eq_smul_one,←word_nil,derivative_word,deltaWord]
  | grade1 p => simp [delta_ι,turn,derivativeFactor,map_sum,map_smul,FreeAlgebra.lift_ι_apply]
  | mul a b ha hb => simp only [delta_mul,map_mul,map_add,ha,hb]
  | add a b ha hb => simp only [map_add,ha,hb]

theorem derivative_poly (μ : Fin 4) (n : ℕ) (P : Raw) (h : P ∈ polyDim n) :
    derivativeRaw μ P ∈ polyDim (n+2) := by
  change P ∈ rawDim n ∧ ∀ u, turn u P=P at h
  change derivativeRaw μ P ∈ rawDim (n+2) ∧ ∀ u, turn u (derivativeRaw μ P)=derivativeRaw μ P
  constructor
  · rw [←countDim_one] at h ⊢
    exact delta_raw_count μ h.1
  · intro u; rw [turn_delta,h.2 u]

#print axioms LinearJets.RadialRaw.delta_mul
#print axioms LinearJets.RadialRaw.delta_raw_count
#print axioms LinearJets.RadialRaw.turn_delta
#print axioms LinearJets.RadialRaw.derivative_poly
end LinearJets.RadialRaw
