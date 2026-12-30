import Paper.Invariance

/-! # Step 11: the gluino mass stays zero -/
namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- `f` is the Berezin integral against `c exp S`, where `S` commutes with everything and has no constant term.
All even elements commute with everything. -/
structure IsInteraction (f : Grassmann N →ₗ[ℂ] ℂ) (c : ℂ) (S : Grassmann N) : Prop where
  nonzero : c ≠ 0
  central : S ∈ Central (Component N)
  body : body S = 0
  weight : ∀ A, f A = berezinOn (c • grassExp S * A)

lemma quarter_square : (diagonal quarter : FieldOp N)*diagonal quarter = -1 := by
  rw [diagonal_mul_diagonal,← diagonal_one]
  refine Eq.trans ?_ (diagonal_neg _).symm
  congr 1; funext p
  unfold quarter chirality; split_ifs
  · rw [_root_.zpow_one,I_mul_I]
  · rw [_root_.zpow_neg_one,inv_I,neg_mul_neg,I_mul_I]
lemma quarter_det : det (diagonal quarter : FieldOp N) = 1 := by
  rw [det_diagonal,Fintype.prod_prod_type]
  refine Finset.prod_eq_one fun x _ => ?_
  rw [Fintype.prod_prod_type]
  simp [quarter,chirality,Fin.prod_univ_four]
  calc _ = -((I*I)^3) := by ring
    _ = 1 := by rw [I_mul_I]; norm_num
lemma quarter_word (l : List (Component N)) : (l.map quarter).prod = I^((l.map chirality).sum) := by
  induction l with
  | nil => simp
  | cons p l ih => rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.sum_cons,zpow_add₀ I_ne_zero]; rfl
lemma power_four {k : ℤ} (h : I^k = 1) : (4:ℤ) ∣ k := by
  have e : k=4*(k/4)+k%4 := (Int.mul_ediv_add_emod k 4).symm
  rw [e,zpow_add₀ I_ne_zero,_root_.zpow_mul,show (I^(4:ℤ) : ℂ)=1 by norm_cast; exact I_pow_four,_root_.one_zpow,one_mul] at h
  have a := Int.emod_nonneg k (show (4:ℤ) ≠ 0 by norm_num); have b := Int.emod_lt_of_pos k (show (0:ℤ)<4 by norm_num)
  refine Int.dvd_of_emod_eq_zero ?_
  interval_cases c : k%4
  · rfl
  · rw [zpow_one] at h; exact absurd (congrArg Complex.re h) (by simp)
  · rw [show (I^(2:ℤ) : ℂ)=-1 from (zpow_ofNat I 2).trans I_sq] at h; exact absurd (congrArg Complex.re h) (by norm_num)
  · rw [show (I^(3:ℤ) : ℂ)=-I by norm_cast; exact I_pow_three] at h; exact absurd (congrArg Complex.re h) (by simp)
/-- An invariant functional has an interaction whenever its weight has a constant term, and every coefficient of the
interaction has a chirality divisible by four. -/
theorem interaction_chirality {f : Grassmann N →ₗ[ℂ] ℂ} (h : ∀ A, f (subst (diagonal quarter) A) = f A) :
    (body (weightOf f) ≠ 0 → ∃ c S, IsInteraction f c S) ∧
    ∀ c S, IsInteraction f c S → ∀ l, coefficient l S ≠ 0 → (4:ℤ) ∣ (l.map chirality).sum := by
  have w := weight_invariant quarter_det h
  constructor
  · intro b
    have e : subst (-1 : FieldOp N) (weightOf f)=weightOf f := by
      rw [← quarter_square,← subst_comp,w,w]
    obtain ⟨S,hS,bS,q⟩ := interaction_exists e b
    exact ⟨_,S,b,hS,bS,fun A => by rw [← q]; exact weightOf_spec f A⟩
  · intro c S hS l hl
    have q := weight_unique hS.weight
    have s : subst (diagonal quarter) S=S :=
      interaction_invariant (by rw [quarter_det]; exact isUnit_one) hS.nonzero hS.central hS.body rfl (by rw [q]; exact w)
    have k := coefficient_diagonal quarter l S
    rw [s,quarter_word] at k
    exact power_four (mul_right_cancel₀ hl (k.symm.trans (one_mul _).symm))

/-- **Step 11.** Consider the lattice theory with a weight that vanishes unless the plaquettes are close to one, on a
lattice whose period is a multiple of `2B`. After any number of block steps, and at almost every block field:
(1) the integral over the remaining gluino fields is the Berezin integral against `c exp S`, provided that its weight has
a constant term;
(2) every coefficient of such an interaction `S` belongs to a product of fields with chirality divisible by four;
(3) in particular `S` has no mass term: the coefficient of two components of equal chirality vanishes. -/
theorem step11 : ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ (N : ℕ+) (k : ℕ), (∃ M : ℕ+, fine N k = M*2*B) →
    ∀ (w : Weight (fine N k)) (cut : Lattice (fine N k)),
    (∀ U, w.density U ≠ 0 → ∀ x i j, i ≠ j → ‖(plaquette U x i j).val - 1‖ ≤ ε) →
    ∀ᵐ V ∂((original cut w).blocks k).measure,
      let f := ((original cut w).blocks k).gluino V
      (body (weightOf f) ≠ 0 → ∃ c S, IsInteraction f c S) ∧
      ∀ c S, IsInteraction f c S →
        (∀ l, coefficient l S ≠ 0 → (4:ℤ) ∣ (l.map chirality).sum) ∧
        ∀ p q, chirality p = chirality q → coefficient [p,q] S = 0 := by
  obtain ⟨B₀,H⟩ := index_multiple
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,he,I⟩ := H B hB
  refine ⟨ε,he,fun N k hM w cut small => ?_⟩
  have ch : (original cut w).Chiral := by
    refine original_chiral cut w fun U hU => ?_
    have s := small U hU
    obtain ⟨M,e⟩ := hM
    clear small hU
    revert cut U
    clear w
    generalize fine N k = L at *
    subst e
    exact fun cut U s => (I M cut U s).2
  filter_upwards [blocks_chiral k _ ch] with V hV
  obtain ⟨a,b⟩ := interaction_chirality hV
  refine ⟨a,fun c S hS => ⟨b c S hS,fun p q e => ?_⟩⟩
  by_contra n
  have d := b c S hS _ n
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,e] at d
  unfold chirality at d; split_ifs at d <;> omega
end
end Paper
