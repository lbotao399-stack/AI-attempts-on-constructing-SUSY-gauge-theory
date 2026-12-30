import TargetReconstruction.TargetLabels.Ops

/-!
# The clauses of the target

A theory with labels in `Field → ℂ` satisfies `Paper.IsWightman` for the unit vectors.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Linearity in the label -/

section linear
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

/-- The field at fixed test function and vector, as a linear map of the label. -/
def Wightman.labelMap (h : Wightman o T) (f : Test) (ψ : T.domain) : V →ₗ[ℂ] T.domain where
  toFun v := T.field v f ψ
  map_add' v w := by simpa using h.linear_label 1 v w f ψ
  map_smul' z v := by
    have z₀ : T.field 0 f ψ = 0 := by simpa using h.linear_label 1 0 0 f ψ
    simpa [z₀] using h.linear_label z v 0 f ψ
end linear

variable {o : Ops (Field → ℂ)} {T : Theory (Field → ℂ)}

/-- A field is the combination of the fields of the target with the coefficients of its label. -/
lemma field_expand (h : Wightman o T) (v : Field → ℂ) (f : Test) (ψ : T.domain) :
    T.field v f ψ = ∑ m, v m • T.field (Pi.single m 1) f ψ :=
  label_sum (h.labelMap f ψ) v

/-! ## Parity -/

lemma isConj_neg_one : IsConj (-1) (-1) := by
  unfold IsConj; ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma lorentz_neg_one : lorentz (-1) = 1 := by
  ext μ ν
  have h : lor (-1) (-1) = lor 1 1 := by ext μ ν; simp [lor]
  have e := lor_conj isConj_neg_one μ ν
  rw [h,lor_one] at e
  have e' : ((lorentz (-1) μ ν : ℝ) : ℂ) = ((1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν : ℝ) := by
    rw [← e]; by_cases h : μ = ν <;> simp [Matrix.one_apply,h]
  exact_mod_cast e'

lemma spinor_neg_one : spinor (-1)⁻¹ = -1 := by
  have i : (-1 : SL2)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  rw [← spin_conj isConj_neg_one]; unfold spin; rw [i]
  simpa using blocks_scalar (-1)

/-- The bilinears are even. -/
lemma par_bilinear (ho : ForTarget o) (u : Bool) : o.par (Pi.single (.bilinear u) 1) = Pi.single (.bilinear u) 1 := by
  refine (ho.rot _ _ isConj_neg_one _).trans ?_
  ext m; rcases m with v|_ <;> simp [covariance,Pi.single_apply,eq_comm]

/-- The products of field strength and gluino are odd. -/
lemma par_strength (ho : ForTarget o) (ρ σ α : Fin 4) :
    o.par (Pi.single (.strength ρ σ α) 1) = -Pi.single (.strength ρ σ α) 1 := by
  refine (ho.rot _ _ isConj_neg_one _).trans ?_
  ext m; rcases m with v|⟨ρ',σ',β⟩
  · simp [covariance]
  · simp only [covariance,lorentz_neg_one,spinor_neg_one,Matrix.neg_apply,Matrix.one_apply,Pi.neg_apply,Pi.single_apply,Field.strength.injEq,@eq_comm _ β α]
    by_cases a : ρ' = ρ <;> by_cases b : σ' = σ <;> by_cases c : α = β <;> simp [a,b,c]

/-! ## The clauses -/

lemma target_adjoint (h : Wightman o T) (ho : ForTarget o) (l : Field) (f g : Test) (ψ χ : T.domain) (e : ∀ x, g x = star (f x)) :
    ⟪(T.field (Pi.single l 1) f ψ : T.H), χ⟫_ℂ = ∑ m, conjugation l m * ⟪(ψ:T.H), T.field (Pi.single m 1) g χ⟫_ℂ := by
  rw [h.adjoint _ f g ψ χ e,ho.star,field_expand h,Submodule.coe_sum,inner_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [Submodule.coe_smul,inner_smul_right]

lemma target_covariant (h : Wightman o T) (ho : ForTarget o) (a : Space) (A : SL2) (l : Field) (f g : Test) (ψ χ : T.domain)
    (e : ∀ x : Space, g (a + WithLp.toLp 2 (lorentz A *ᵥ x.ofLp)) = f x) (e' : T.poincare a A ψ = χ) :
    T.poincare a A (T.field (Pi.single l 1) f ψ) = ∑ m, covariance A l m • (T.field (Pi.single m 1) g χ : T.H) := by
  have c : IsConj A (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) := rfl
  rw [h.covariant a A _ _ f g ψ χ c e e',ho.rot _ _ c,field_expand h,Submodule.coe_sum]
  exact Finset.sum_congr rfl fun m _ => Submodule.coe_smul _ _

lemma lorentzForm_sub_comm (x y : Space) : lorentzForm (x-y) (x-y) = lorentzForm (y-x) (y-x) := by
  unfold lorentzForm; refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.sub_apply]; ring

lemma target_local (h : Wightman o T) (ho : ForTarget o) (l m : Field) (f g : Test)
    (s : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0) (ψ : T.domain) :
    T.field (Pi.single l 1) f (T.field (Pi.single m 1) g ψ) =
      (open Classical in if l.fermionic ∧ m.fermionic then -1 else 1 : ℂ) • T.field (Pi.single m 1) g (T.field (Pi.single l 1) f ψ) := by
  rcases l with u|⟨ρ,σ,α⟩
  · rw [if_neg (fun k => k.1),one_smul]; exact h.local_even _ _ f g s (par_bilinear ho u) ψ
  · rcases m with v|⟨ρ',σ',β⟩
    · rw [if_neg (fun k => k.2),one_smul]
      exact (h.local_even _ _ g f (fun y hy x hx => lorentzForm_sub_comm x y ▸ s x hx y hy) (par_bilinear ho v) ψ).symm
    · rw [if_pos ⟨trivial,trivial⟩,neg_smul,one_smul]
      exact h.local_odd _ _ f g s (par_strength ho ρ σ α) (par_strength ho ρ' σ' β) ψ

/-- The word of the target is the word of the unit vectors. -/
lemma word_toTarget (T : Theory (Field → ℂ)) (w : List (Field × Test)) (ψ : T.domain) :
    T.toTarget.word w ψ = T.word (w.map fun e => (Pi.single e.1 1,e.2)) ψ := by
  induction w with
  | nil => rfl
  | cons e w ih => exact congrArg (T.field (Pi.single e.1 1) e.2) ih

/-- Every word is a combination of words of the target. -/
lemma word_mem_span (h : Wightman o T) (Ω : T.domain) (w : List ((Field → ℂ) × Test)) :
    T.word w Ω ∈ Submodule.span ℂ (Set.range fun w : List (Field × Test) => T.word (w.map fun e => (Pi.single e.1 1,e.2)) Ω) := by
  induction w with
  | nil => exact Submodule.subset_span ⟨[],rfl⟩
  | cons e w ih =>
    change T.field e.1 e.2 (T.word w Ω) ∈ _
    rw [field_expand h]
    refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction (p := fun χ _ => T.field (Pi.single m 1) e.2 χ ∈ _) ?_ ?_ ?_ ?_ ih
    · rintro _ ⟨w',rfl⟩; exact Submodule.subset_span ⟨(m,e.2) :: w',rfl⟩
    · simp only [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; simp only [map_add]; exact Submodule.add_mem _ hx hy
    · intro z x _ hx; simp only [map_smul]; exact Submodule.smul_mem _ _ hx

lemma target_cyclic (h : Wightman o T) :
    Dense (Submodule.span ℂ {ψ : T.H | ∃ w : List (Field × Test), ψ = T.word (w.map fun e => (Pi.single e.1 1,e.2)) ⟨T.vacuum,h.vacuum_mem⟩} : Set T.H) := by
  refine h.cyclic.mono (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_))
  rintro _ ⟨w,rfl⟩
  have k := Submodule.mem_map_of_mem (f := T.domain.subtype) (word_mem_span h ⟨T.vacuum,h.vacuum_mem⟩ w)
  rw [Submodule.map_span] at k
  refine Submodule.span_mono ?_ k
  rintro _ ⟨_,⟨w',rfl⟩,rfl⟩; exact ⟨w',rfl⟩

lemma target_boundary (h : Wightman o T) {k : ℕ} (l : Fin k → Field) (f : Fin k → Test) :
    (∀ ε > 0, Integrable fun x : Fin k → Space => (∏ j, f j (x j)) * T.toTarget.continued l (shifted ε x)) ∧
    Tendsto (fun ε => ∫ x : Fin k → Space, (∏ j, f j (x j)) * T.toTarget.continued l (shifted ε x)) (𝓝[>] 0)
      (𝓝 ⟪T.vacuum, (T.word ((List.ofFn fun j => (l j,f j)).map fun e => (Pi.single e.1 1,e.2)) ⟨T.vacuum,h.vacuum_mem⟩ : T.H)⟫_ℂ) := by
  rw [List.map_ofFn]; exact h.boundary (fun j => Pi.single (l j) 1) f

/-- The clauses of `Wightman`, a unique vacuum and the antisymmetry of the field strength give the clauses of the target. -/
theorem targetWightman : TargetWightman := by
  intro o ho T h u as
  exact {
    vacuum_unit := h.vacuum_unit
    vacuum_mem := h.vacuum_mem
    cyclic := by simp only [word_toTarget]; exact target_cyclic h
    linear := fun l => h.linear _
    tempered := fun l => h.tempered _
    adjoint := fun l f g ψ χ => target_adjoint h ho l f g ψ χ
    poincare_one := h.poincare_one
    poincare_mul := h.poincare_mul
    poincare_continuous := h.poincare_continuous
    poincare_domain := h.poincare_domain
    momentum_domain := h.momentum_domain
    spectrum := fun f hf => h.spectrum f fun p => hf p.ofLp
    vacuum_invariant := h.vacuum_invariant
    vacuum_unique := u
    covariant := fun a A l f g ψ χ => target_covariant h ho a A l f g ψ χ
    local_ := fun l m f g s ψ => target_local h ho l m f g s ψ
    antisymmetric := fun ρ σ α f ψ => LinearMap.congr_fun (as ρ σ α f) ψ
    analytic := fun l => h.analytic _
    boundary := fun l f => by rw [word_toTarget]; exact target_boundary h l f }

end
end TargetReconstruction
