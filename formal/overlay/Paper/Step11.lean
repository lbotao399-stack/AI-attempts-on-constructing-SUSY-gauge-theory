import Paper.Bilinear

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

/-- The selection rule for the weight itself. It does not need an interaction. -/
theorem weight_chirality {f : Grassmann N →ₗ[ℂ] ℂ} (h : ∀ A, f (subst (diagonal quarter) A) = f A) (l : List (Component N))
    (n : coefficient l (weightOf f) ≠ 0) : (4:ℤ) ∣ (l.map chirality).sum := by
  have k := coefficient_diagonal quarter l (weightOf f)
  rw [weight_invariant quarter_det h,quarter_word] at k
  exact power_four (mul_right_cancel₀ n (k.symm.trans (one_mul _).symm))
lemma equal_chirality {p q : Component N} (e : chirality p = chirality q) : ¬ (4:ℤ) ∣ ([p,q].map chirality).sum := by
  intro d
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,e] at d
  unfold chirality at d; split_ifs at d <;> omega

/-- **Step 11.** Consider the lattice theory with a weight that vanishes unless the plaquettes are close to one, on a
lattice whose period is a multiple of `2B`. After any number of block steps, and at almost every block field, the integral
over the remaining gluino fields is the Berezin integral against an element `W` of the Grassmann algebra. Then:
(1) every product of gluino fields that occurs in `W` has chirality divisible by four, so no product of two fields of equal
chirality occurs;
(2) if `W` has a constant term, then `W = c exp S`; every product of fields in every such `S` has chirality divisible by four;
in particular `S` has no mass term. (At a gauge field of nonzero index the constant term of `W` can vanish. Then only (1) applies.)
(3) In the lattice theory of the target theorem the integral of the chiral bilinears vanishes. -/
theorem step11 : ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ),
    (∀ (N : ℕ+) (k : ℕ), (∃ M : ℕ+, fine N k = M*2*B) → ∀ (w : Weight (fine N k)) (cut : Lattice (fine N k)),
      (∀ U, w.density U ≠ 0 → ∀ x i j, i ≠ j → ‖(plaquette U x i j).val - 1‖ ≤ ε) →
      ∀ᵐ V ∂((original cut w).blocks k).measure,
        let f := ((original cut w).blocks k).gluino V
        (∀ A, f A = berezinOn (weightOf f * A)) ∧
        (∀ l, coefficient l (weightOf f) ≠ 0 → (4:ℤ) ∣ (l.map chirality).sum) ∧
        (∀ p q, chirality p = chirality q → coefficient [p,q] (weightOf f) = 0) ∧
        (body (weightOf f) ≠ 0 → ∃ c S, IsInteraction f c S) ∧
        ∀ c S, IsInteraction f c S →
          (∀ l, coefficient l S ≠ 0 → (4:ℤ) ∣ (l.map chirality).sum) ∧
          ∀ p q, chirality p = chirality q → coefficient [p,q] S = 0) ∧
    ∀ (N : ℕ+), (∃ M : ℕ+, N = M*2*B) → ∀ (β : ℝ) (c : SU2 → ℝ), IsCutoff c → (∀ g, c g ≠ 0 → ‖g.val - 1‖ ≤ ε) →
      ∀ (x : Lattice N) (u : Bool), latticeIntegral β c (fun U => latticeField x U (.bilinear u)) = 0 := by
  obtain ⟨B₀,H⟩ := index_multiple
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,he,I⟩ := H B hB
  have J : ∀ (N : ℕ+), (∃ M : ℕ+, N = M*2*B) → ∀ (cut : Lattice N) (U : GaugeField (N*2)),
      (∀ x i j, i ≠ j → ‖(plaquette U x i j).val - 1‖ ≤ ε) → Regular (fermionLinks U) ∧ ∃ k : ℤ, latticeIndex cut (fermionLinks U) = 4 * k := by
    rintro N ⟨M,rfl⟩ cut U h; exact I M cut U h
  refine ⟨ε,he,fun N k hM w cut small => ?_,fun N hM β c hc small x u => ?_⟩
  · have ch : (original cut w).Chiral := original_chiral cut w fun U hU => (J _ hM cut U (small U hU)).2
    filter_upwards [blocks_chiral k _ ch] with V hV
    obtain ⟨a,b⟩ := interaction_chirality hV
    refine ⟨weightOf_spec _,weight_chirality hV,fun p q e => ?_,a,fun c S hS => ⟨b c S hS,fun p q e => ?_⟩⟩ <;> by_contra n
    · exact equal_chirality e (weight_chirality hV _ n)
    · exact equal_chirality e (b c S hS _ n)
  · unfold latticeIntegral
    refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
    by_cases d : wilsonWeight β c U=0
    · simp [d]
    have s : ∀ x i j, i ≠ j → ‖(plaquette U x i j).val - 1‖ ≤ ε := by
      have k : ∀ y (a b : Fin 4), a<b → size (plaquette U y a b) ≤ ε := fun y a b ab => by
        have := (Finset.prod_ne_zero_iff.mp d) (y,a,b) (Finset.mem_univ _)
        rw [if_pos ab] at this
        exact small _ (right_ne_zero_of_mul this)
      intro y i j ij
      rcases lt_or_gt_of_ne ij with q | q
      · exact k y i j q
      · rw [plaquette_flip]; exact (size_inv _).le.trans (k y j i q)
    obtain ⟨r,m,hm⟩ := J N hM (opposite N) U s
    have z := bilinear_vanishes (opposite N) (fermionLinks U) r hm U x u
    change (wilsonWeight β c U:ℂ)*berezin (gaussian (onSpin chargeConj*overlap (opposite N) (fermionLinks U))*latticeField x U (.bilinear u))=0
    rw [z,mul_zero]
end
end Paper
