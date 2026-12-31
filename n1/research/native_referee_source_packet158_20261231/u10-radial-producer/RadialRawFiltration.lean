import RadialRawInverse

/-! From the concrete generator correction to global finite polynomial
inverse. The sole remaining algebraic hypothesis in this module is the
explicit generator_raise bound, obtained by the radial jet recursion. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace LinearJets.RadialRaw

theorem countDim_word (l : List Factor) {n k : ℕ}
    (hw : wordWeight l ≤ n) (hc : k ≤ l.length) :
    word l ∈ countDim n k :=
  Submodule.subset_span ⟨l,hw,hc,rfl⟩

theorem countDim_mono {n m k j : ℕ} (hn : n ≤ m) (hk : j ≤ k) :
    countDim n k ≤ countDim m j := by
  apply Submodule.span_mono
  rintro P ⟨l,hw,hc,rfl⟩
  exact ⟨l,hw.trans hn,hk.trans hc,rfl⟩

theorem countDim_mul {n m k j : ℕ} {P Q : Raw}
    (hP : P ∈ countDim n k) (hQ : Q ∈ countDim m j) :
    P*Q ∈ countDim (n+m) (k+j) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [countDim,countDim,Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_,⟨l,hl,hk,rfl⟩,_,⟨q,hq,hj,rfl⟩,rfl⟩
  refine ⟨l++q,?_,?_,(word_append l q).symm⟩
  · simpa [wordWeight] using Nat.add_le_add hl hq
  · simpa using Nat.add_le_add hk hj

theorem weight_min (l : List Factor) : 3*l.length ≤ wordWeight l := by
  induction l with
  | nil => simp [wordWeight]
  | cons p l ih =>
    have h : 3 ≤ p.1.weight := by
      rcases p with ⟨p,a⟩
      cases p <;> simp [Letter.weight] <;> omega
    simpa [wordWeight,Nat.mul_succ,add_comm,add_left_comm,add_assoc] using
      Nat.add_le_add h ih

theorem countDim_eq_bot {n k : ℕ} (h : n < 3*k) : countDim n k = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro _ ⟨l,hw,hk,rfl⟩
  have t := weight_min l
  omega

/-- Actual bound needed for each concrete generator; note the orientation
1-E, not a new endomorphism. -/
def GeneratorRaise : Prop :=
  ∀ p : Factor, correction (FreeAlgebra.ι ℂ p) ∈ countDim p.1.weight 2

theorem expand_generator_count (h : GeneratorRaise) (p : Factor) :
    expandL (FreeAlgebra.ι ℂ p) ∈ countDim p.1.weight 1 := by
  have a : FreeAlgebra.ι ℂ p ∈ countDim p.1.weight 1 := by
    rw [← word_one]
    exact countDim_word [p] (by simp [wordWeight]) (by simp)
  have b := countDim_mono (le_refl p.1.weight) (by decide : 1 ≤ 2) (h p)
  have e : expandL (FreeAlgebra.ι ℂ p) =
      FreeAlgebra.ι ℂ p - correction (FreeAlgebra.ι ℂ p) := by
    simp [correction]
  rw [e]
  exact Submodule.sub_mem _ a b

theorem expand_word_count (h : GeneratorRaise) (l : List Factor) :
    expandL (word l) ∈ countDim (wordWeight l) l.length := by
  induction l with
  | nil =>
    change expand (word []) ∈ _
    rw [word_nil,map_one,← word_nil]
    exact countDim_word [] le_rfl le_rfl
  | cons p l ih =>
    change expand (word (p::l)) ∈ _
    rw [word_cons,map_mul]
    exact countDim_mul (expand_generator_count h p) ih

theorem correction_word_count (h : GeneratorRaise) (l : List Factor) :
    correction (word l) ∈ countDim (wordWeight l) (l.length+1) := by
  induction l with
  | nil => simp [correction,expandL,word_nil]
  | cons p l ih =>
    have a := h p
    have b := expand_word_count h l
    have c : FreeAlgebra.ι ℂ p ∈ countDim p.1.weight 1 := by
      rw [← word_one]
      exact countDim_word [p] (by simp [wordWeight]) (by simp)
    have eq : correction (word (p::l)) =
        correction (FreeAlgebra.ι ℂ p) * expandL (word l) +
          FreeAlgebra.ι ℂ p * correction (word l) := by
      change word (p::l) - expand (word (p::l)) =
        (FreeAlgebra.ι ℂ p-expand (FreeAlgebra.ι ℂ p))*expand (word l) +
          FreeAlgebra.ι ℂ p*(word l-expand (word l))
      rw [word_cons,map_mul,sub_mul,mul_sub]
      abel
    rw [eq]
    have ha := countDim_mul a b
    have hb := countDim_mul c ih
    exact Submodule.add_mem _ (by simpa [wordWeight,add_comm,add_left_comm,add_assoc] using ha)
      (by simpa [wordWeight,add_comm,add_left_comm,add_assoc] using hb)

theorem correction_raises (h : GeneratorRaise) {n k : ℕ} {P : Raw}
    (hP : P ∈ countDim n k) : correction P ∈ countDim n (k+1) := by
  unfold countDim at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l,hw,hk,rfl⟩ := hP
    exact countDim_mono hw (Nat.succ_le_succ hk) (correction_word_count h l)
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem correction_power_count (h : GeneratorRaise) {n k : ℕ} {P : Raw}
    (hP : P ∈ countDim n k) (j : ℕ) :
    (correction^j) P ∈ countDim n (k+j) := by
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    rw [pow_succ',LinearMap.mul_apply]
    exact correction_raises h ih

theorem correction_nilpotent (h : GeneratorRaise) {n : ℕ} {P : Raw}
    (hP : P ∈ countDim n 0) : (correction^(n/3+1)) P = 0 := by
  have t := correction_power_count h hP (n/3+1)
  rw [zero_add,countDim_eq_bot (by omega)] at t
  exact t

theorem exists_countDim (P : Raw) : ∃ n, P ∈ countDim n 0 := by
  induction mem_word P using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l,rfl⟩ := hP
    exact ⟨wordWeight l,countDim_word l le_rfl (Nat.zero_le _)⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    exact ⟨max n m,Submodule.add_mem _ (countDim_mono (le_max_left _ _) le_rfl hn)
      (countDim_mono (le_max_right _ _) le_rfl hm)⟩
  | smul c x _ hx =>
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,Submodule.smul_mem _ _ hn⟩

theorem expand_bijective_of_raise (h : GeneratorRaise) : Function.Bijective expandL := by
  constructor
  · intro P Q e
    obtain ⟨n,hn⟩ := exists_countDim (P-Q)
    have t := inverse_right_at n (P-Q) (correction_nilpotent h hn)
    rw [map_sub,e,sub_self,map_zero] at t
    exact sub_eq_zero.mp t.symm
  · intro Q
    obtain ⟨n,hn⟩ := exists_countDim Q
    exact ⟨inverseAt n Q,inverse_left_at n Q (correction_nilpotent h hn)⟩

#print axioms LinearJets.RadialRaw.countDim_mul
#print axioms LinearJets.RadialRaw.weight_min
#print axioms LinearJets.RadialRaw.countDim_eq_bot
#print axioms LinearJets.RadialRaw.correction_word_count
#print axioms LinearJets.RadialRaw.correction_raises
#print axioms LinearJets.RadialRaw.correction_nilpotent
#print axioms LinearJets.RadialRaw.expand_bijective_of_raise
end LinearJets.RadialRaw
