import GoT.Compat
import GoT.Lib.Terms
import GoT.Stmt.LabelAlgebra
import GoT.Stmt.RotationCovariance
import GoT.Stmt.DescentForm
import GoT.Sanity

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
namespace GoT
namespace DescentForm
variable {T : Theory}

theorem dim_dd (h : Core T) {n V} (hV : V ∈ T.dim n) (α β) : T.dd α β V ∈ T.dim (n+2) := by
  simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (h.der_dim _ _ _ hV)

theorem dim_bi (h : Core T) (α β) : T.bi T.R α β ∈ T.dim 6 :=
  Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (h.R_dim μ)

theorem dd_comm (L : Stmt.LabelAlgebra) (h : Core T) (α β γ δ V) :
    T.dd α β (T.dd γ δ V) = T.dd γ δ (T.dd α β V) := by
  have c := (L T h).2.2.2.2.2.2.2
  simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [c, smul_comm]

theorem δb_dd (L : Stmt.LabelAlgebra) (h : Core T) (α β γ V) :
    T.δb α (T.dd β γ V) = T.dd β γ (T.δb α V) := by
  have c := (L T h).2.2.2.2.2.2.1
  simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, (c _ _ _).2]

theorem δ_dd (L : Stmt.LabelAlgebra) (h : Core T) (α β γ V) :
    T.δ α (T.dd β γ V) = T.dd β γ (T.δ α V) := by
  have c := (L T h).2.2.2.2.2.2.1
  simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, (c _ _ _).1]

theorem ep : epsd 0 1 = -1 := by simp [epsd, eps]

/-- the primitive, both minus-type orders -/
def f0 (T : Theory) (α β β' : Fin 2) : T.L :=
  (T.a : ℂ)⁻¹ • T.δ α (T.aform β β') + (3 / (2 * T.rb * T.a * epsd 0 1)) • T.dd β β' (T.bi T.R α 1)

theorem aform_top (h : Core T) (β) : T.aform β 1 = T.desc β := by
  rw [Theory.aform, h.δbR, Theory.desc]; simp [epsd, eps]

theorem aform_desc (L : Stmt.LabelAlgebra) (h : Core T) (β β') :
    T.δb 0 (T.aform β β') = T.dd β β' T.φ := by
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have r0 := h.rb_ne
  fin_cases β'
  · have sq : T.δb 0 (T.δb 0 (T.bi T.R β 1)) = 0 := by
      have := (L T h).2.2.2.2.1 0 0 (T.bi T.R β 1)
      rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at this
    have an := congrArg (T.δb 0) (h.anomaly β)
    have mx := (L T h).2.2.2.2.2.1 β 0 T.φ
    rw [(h.chiral 0).1, map_zero, zero_add] at mx
    rw [map_sub, sq, map_smul] at an
    change T.δb 0 (T.aform β 0) = T.dd β 0 T.φ
    have mx' : T.δb 0 (T.lam β) = (T.a : ℂ) • T.dd β 0 T.φ := mx
    rw [mx'] at an
    have : T.δb 0 (T.δb 1 (T.bi T.R β 0)) = (2 * T.rb / 3 * T.a) • T.dd β 0 T.φ := by
      linear_combination (norm := module) -an
    rw [Theory.aform, map_smul, this, smul_smul, ep]
    convert one_smul ℂ _ using 2
    field_simp <;> ring
  · change T.δb 0 (T.aform β 1) = T.dd β 1 T.φ
    rw [aform_top h]
    exact h.desc_descends (L T h).2.2.2.2.1 (L T h).2.2.2.2.2.1 β

theorem f0_prim (L : Stmt.LabelAlgebra) (h : Core T) (α β β') :
    T.dd α 0 (T.aform β β') - T.dd β β' (T.aform α 0) = T.δb 0 (f0 T α β β') := by
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have r0 := h.rb_ne
  have mx := (L T h).2.2.2.2.2.1 α 0 (T.aform β β')
  rw [aform_desc L h, δ_dd L h] at mx
  have an := congrArg (T.dd β β') (h.anomaly α)
  rw [f0, map_add, map_smul, map_smul, δb_dd L h,
    show T.δb 0 (T.δ α (T.aform β β')) = (T.a : ℂ) • T.dd α 0 (T.aform β β') - T.dd β β' (T.lam α) from
      eq_sub_of_add_eq' mx, ep]
  rw [map_sub, map_smul] at an
  rw [show T.dd β β' (T.δb 0 (T.bi T.R α 1)) = T.dd β β' (T.δb 1 (T.bi T.R α 0)) +
    (-(2 * T.rb / 3)) • T.dd β β' (T.lam α) by rw [← an]; abel]
  simp only [Theory.aform, ep, map_smul]
  match_scalars <;> field_simp <;> first | ring1 | (simp; done) | (simp; ring) |
        exact Or.inl (Or.inl (by ring))

/-- the strengthened node: `b` can be chosen antisymmetric -/
theorem descent (L : Stmt.LabelAlgebra) (h : Core T) :
  (∀ β, T.aform β 1 = T.desc β) ∧
  (∀ β β', T.δb 0 (T.aform β β') = T.dd β β' T.φ) ∧
  ∃ b : Fin 2 → Fin 2 → Fin 2 → Fin 2 → T.L, (∀ α α' β β', b α α' β β' ∈ T.dim 8) ∧
    ∀ α α' β β', T.dd α α' (T.aform β β') - T.dd β β' (T.aform α α') = T.δb 0 (b α α' β β') := by
  refine ⟨aform_top h, aform_desc L h, ?_⟩
  obtain ⟨B, hB, -, -, eB⟩ := h.curl_exact
  have fd (α β β') : f0 T α β β' ∈ T.dim 8 := by
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (h.δ_dim _ 7 _ ?_).1)
      (Submodule.smul_mem _ _ (dim_dd h (dim_bi h _ _) _ _))
    exact Submodule.smul_mem _ _ (h.δ_dim _ 6 _ (dim_bi h _ _)).2
  refine ⟨fun α α' β β' => if α' = 0 then f0 T α β β' else if β' = 0 then -f0 T β α α' else
    eps α β • B, fun α α' β β' => ?_, fun α α' β β' => ?_⟩
  · dsimp only; split_ifs
    · exact fd _ _ _
    · exact Submodule.neg_mem _ (fd _ _ _)
    · exact Submodule.smul_mem _ _ hB
  · dsimp only; split_ifs with p q
    · rw [p, f0_prim L h]
    · rw [q, map_neg, ← f0_prim L h]; abel
    · have p' : α' = 1 := by omega
      have q' : β' = 1 := by omega
      subst p' q'
      rw [aform_top h, aform_top h, map_smul, ← eB, Theory.curl]
      fin_cases α <;> fin_cases β <;> simp [eps]


/-! strengthened node: antisymmetric and covariant primitive -/
def bb (T : Theory) (B : T.L) (α α' β β' : Fin 2) : T.L :=
  if α' = 0 then (if β' = 0 then (1/2 : ℂ) • (f0 T α β 0 - f0 T β α 0) else f0 T α β β')
  else if β' = 0 then -f0 T β α α' else eps α β • B

theorem inv_diag (z : ℂ) (D : SL2) (hD : D.1 = !![z, 0; 0, z⁻¹]) :
    (D⁻¹).1 = !![z⁻¹, 0; 0, z] ∧ z ≠ 0 := by
  constructor
  · rw [Matrix.SpecialLinearGroup.coe_inv, hD, Matrix.adjugate_fin_two]; simp
  · rintro rfl
    have := D.2
    rw [hD] at this; simp [Matrix.det_fin_two] at this

theorem rot_aform (V : Stmt.RotationCovariance) (h : Core T) (A D : SL2) (z : ℂ)
    (hD : D.1 = !![z, 0; 0, z⁻¹]) (β β') :
    T.rot (A, D) (T.aform β β') = ∑ δ, (z * (D⁻¹).1 β' β' * (A⁻¹).1 β δ) • T.aform δ β' := by
  obtain ⟨e, z0⟩ := inv_diag z D hD
  have v := (V T h A D (T.bi T.R β β')).2.2 1
  rw [Theory.aform, map_smul, v, h.R_vector]
  simp only [Theory.aform, e, Fin.sum_univ_two, map_add, map_smul, ← Matrix.SpecialLinearGroup.coe_inv]
  fin_cases β' <;> simp <;> module

theorem rot_f0 (V : Stmt.RotationCovariance) (h : Core T) (A D : SL2) (z : ℂ)
    (hD : D.1 = !![z, 0; 0, z⁻¹]) (α β β') :
    T.rot (A, D) (f0 T α β β') = ∑ γ, ∑ δ,
      (z * (D⁻¹).1 β' β' * (A⁻¹).1 α γ * (A⁻¹).1 β δ) • f0 T γ δ β' := by
  obtain ⟨e, z0⟩ := inv_diag z D hD
  rw [f0, map_add, map_smul, map_smul, (V T h A D _).2.1, (V T h A D _).1, h.R_vector,
    rot_aform V h A D z hD]
  simp only [f0, e, Fin.sum_univ_two, map_add, map_smul]
  fin_cases β' <;> simp <;> module

theorem descent_strong (L : Stmt.LabelAlgebra) (V : Stmt.RotationCovariance) (h : Core T) :
  ∃ b : Fin 2 → Fin 2 → Fin 2 → Fin 2 → T.L, (∀ α α' β β', b α α' β β' ∈ T.dim 8) ∧
    (∀ α α' β β', T.dd α α' (T.aform β β') - T.dd β β' (T.aform α α') = T.δb 0 (b α α' β β')) ∧
    (∀ α α' β β', b β β' α α' = -b α α' β β') ∧
    ∀ (z : ℂ) (A D : SL2), D.1 = !![z, 0; 0, z⁻¹] → ∀ α α' β β',
      T.rot (A, D) (b α α' β β') = ∑ γ, ∑ δ,
        (z ^ 2 * (D⁻¹).1 α' α' * (D⁻¹).1 β' β' * (A⁻¹).1 α γ * (A⁻¹).1 β δ) • b γ α' δ β' := by
  obtain ⟨B, hB, lB, -, eB⟩ := h.curl_exact
  have fd (α β β') : f0 T α β β' ∈ T.dim 8 := by
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (h.δ_dim _ 7 _ ?_).1)
      (Submodule.smul_mem _ _ (dim_dd h (dim_bi h _ _) _ _))
    exact Submodule.smul_mem _ _ (h.δ_dim _ 6 _ (dim_bi h _ _)).2
  have two (P : Fin 2 → Prop) (a : P 0) (b : P 1) (i) : P i := by
    fin_cases i; exacts [a, b]
  refine ⟨bb T B, fun α α' β β' => ?_, fun α α' β β' => ?_, fun α α' β β' => ?_, ?_⟩
  · unfold bb; split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (fd _ _ _) (fd _ _ _))
    · exact fd _ _ _
    · exact Submodule.neg_mem _ (fd _ _ _)
    · exact Submodule.smul_mem _ _ hB
  · unfold bb; split_ifs with p q q
    · subst p q
      rw [map_smul, map_sub, ← f0_prim L h, ← f0_prim L h]; module
    · rw [p, f0_prim L h]
    · rw [q, map_neg, ← f0_prim L h]; abel
    · have p' : α' = 1 := by omega
      have q' : β' = 1 := by omega
      subst p' q'
      rw [aform_top h, aform_top h, map_smul, ← eB, Theory.curl]
      fin_cases α <;> fin_cases β <;> simp [eps]
  · unfold bb
    revert α' β'
    refine fun α' β' => ?_
    fin_cases α' <;> fin_cases β' <;> simp
    · rw [← smul_neg, neg_sub]
    · fin_cases α <;> fin_cases β <;> simp [eps]
  · intro z A D hD α α' β β'
    obtain ⟨e, z0⟩ := inv_diag z D hD
    have r := rot_f0 V h A D z hD
    have rB : T.rot (A, D) B = z ^ 4 • B := by
      have : ((A, D) : SL2 × SL2) = (1, D) * (A, 1) := by simp
      rw [this, map_mul, Module.End.mul_apply, lB.1, lB.2 z D hD]
    have dA : (A⁻¹).1 0 0 * (A⁻¹).1 1 1 - (A⁻¹).1 0 1 * (A⁻¹).1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact (A⁻¹).2
    generalize hA : (A⁻¹).1 = a at *
    fin_cases α' <;> fin_cases β'
    · simp [bb, r, e, Fin.sum_univ_two]
      match_scalars <;> field_simp <;> first | ring1 | (simp; done) | (simp; ring) |
        exact Or.inl (Or.inl (by ring))
    · simp [bb, r, e, Fin.sum_univ_two]
      match_scalars <;> field_simp <;> first | ring1 | (simp; done) | (simp; ring) |
        exact Or.inl (Or.inl (by ring))
    · simp [bb, r, e, Fin.sum_univ_two]
      match_scalars <;> field_simp <;> first | ring1 | (simp; done) | (simp; ring) |
        exact Or.inl (Or.inl (by ring))
    · simp only [bb, e, Fin.sum_univ_two]
      fin_cases α <;> fin_cases β <;> simp [eps, rB] <;> match_scalars <;>
        first | (ring_nf; done) | linear_combination z^4 * dA | linear_combination -z^4 * dA

end DescentForm

theorem Proof.DescentForm : Stmt.LabelAlgebra → Stmt.RotationCovariance → Stmt.DescentForm := fun L V _ h =>
  ⟨(DescentForm.descent L h).1, (DescentForm.descent L h).2.1, DescentForm.descent_strong L V h⟩

end GoT
