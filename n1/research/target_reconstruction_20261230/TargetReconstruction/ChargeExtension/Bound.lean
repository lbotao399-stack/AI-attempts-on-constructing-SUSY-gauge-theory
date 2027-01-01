import TargetReconstruction.ChargeExtension.Nodes
import TargetReconstruction.ConeFromCharges.Algebra

namespace TargetReconstruction.Extension
open Complex Paper Algebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section

namespace Bound

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → V →ₗ[ℂ] V} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}
  {A Astar : Fin 2 → Core T →ₗ[ℂ] Core T} {E : T.domain →ₗ[ℂ] T.domain}

/-- The spin trace of the charge algebra extracts four times the time momentum. -/
theorem spin_trace (C : CoreLaws o T δ δstar Q Qstar A Astar) (x y : Core T) :
    (∑ α, (⟪ev T (Astar α x), ev T (Astar α y)⟫_ℂ + ⟪ev T (A α x), ev T (A α y)⟫_ℂ)) =
      4 * ⟪ev T x, T.momentum 3 (ev T y)⟫_ℂ := by
  simp only [C.algebra, Fin.sum_univ_two, Cone.sigma00, Cone.sigma11]
  ring

/-- The traced anticommutator represents the shifted energy on words. -/
theorem energy_word (W : Wightman o T) (C : CoreLaws o T δ δstar Q Qstar A Astar)
    (hE : IsEnergy T E) (x : Core T) : ∃ y : Core T, E x.val = y.val := by
  have swap (α : Fin 2) (u v : Core T) :
      ⟪ev T (A α u), ev T v⟫_ℂ = ⟪ev T u, ev T (Astar α v)⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (C.adjoint α v u).symm
  let b := ∑ α, (A α (Astar α x) + Astar α (A α x))
  refine ⟨x + (4 : ℂ)⁻¹ • b, Subtype.ext ?_⟩
  rw [hE x.val]
  change ev T x + T.momentum 3 (ev T x) = ev T (x + (4 : ℂ)⁻¹ • b)
  rw [map_add, map_smul]
  congr 1
  apply (show Dense (Set.range (ev T)) from dense W).eq_of_inner_right ℂ
  rintro _ ⟨u, rfl⟩
  simp only [b, map_sum, map_add, inner_smul_right, inner_sum, inner_add_right,
    ← C.adjoint _ u, ← swap _ u]
  rw [spin_trace C, inv_mul_cancel_left₀ (by norm_num)]

/-- The time momentum is symmetric on the word span. -/
theorem symmetric (C : CoreLaws o T δ δstar Q Qstar A Astar) (x y : Core T) :
    ⟪T.momentum 3 (ev T x), ev T y⟫_ℂ = ⟪ev T x, T.momentum 3 (ev T y)⟫_ℂ := by
  have h := congrArg (conj : ℂ → ℂ) (spin_trace C y x)
  simp only [map_sum, map_add, inner_conj_symm, map_mul, map_ofNat] at h
  rw [spin_trace C] at h
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h.symm

/-- The difference of two squared norms controls the sum of the charge squares. -/
theorem squares (C : CoreLaws o T δ δstar Q Qstar A Astar) (hE : IsEnergy T E) (x : Core T) :
    (∑ α, (‖ev T (Astar α x)‖ ^ 2 + ‖ev T (A α x)‖ ^ 2)) ≤ ‖(E x.val : T.H)‖ ^ 2 := by
  have h := congrArg Complex.re (spin_trace C x x)
  have self (v : T.H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  have four (z : ℂ) : (4 * z).re = 4 * z.re := by norm_num [Complex.mul_re]
  simp only [Complex.re_sum, Complex.add_re, self, four] at h
  rw [h, hE x.val]
  change 4 * RCLike.re ⟪ev T x, T.momentum 3 (ev T x)⟫_ℂ ≤ ‖ev T x + T.momentum 3 (ev T x)‖ ^ 2
  have hn := sq_nonneg ‖ev T x - T.momentum 3 (ev T x)‖
  rw [norm_sub_sq (𝕜 := ℂ)] at hn
  rw [norm_add_sq (𝕜 := ℂ)]
  linarith

/-- Each charge and its adjoint are bounded by the shifted energy on words. -/
theorem one_step (C : CoreLaws o T δ δstar Q Qstar A Astar) (hE : IsEnergy T E)
    (α : Fin 2) (x : Core T) :
    ‖ev T (A α x)‖ ≤ ‖(E x.val : T.H)‖ ∧ ‖ev T (Astar α x)‖ ≤ ‖(E x.val : T.H)‖ := by
  have h : ‖ev T (Astar α x)‖ ^ 2 + ‖ev T (A α x)‖ ^ 2 ≤ ‖(E x.val : T.H)‖ ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun i => ‖ev T (Astar i x)‖ ^ 2 + ‖ev T (A i x)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ α)) (squares C hE x)
  exact ⟨le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) h) (norm_nonneg _),
    le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h) (norm_nonneg _)⟩

/-- Translation covariance transfers the charge to the test vector before differentiation. -/
theorem weak_translate (W : Wightman o T) (D : WordCharges o T δ δstar Q Qstar)
    (C : CoreLaws o T δ δstar Q Qstar A Astar) (α : Fin 2) (x y : Core T) (a : Space) :
    ⟪ev T x, T.poincare a 1 (ev T (A α y))⟫_ℂ =
      ⟪ev T (Astar α x), T.poincare a 1 (ev T y)⟫_ℂ := by
  obtain ⟨z, hz⟩ := moved W a 1 y
  rw [hz, C.adjoint, (C.agree α y).1, (C.agree α z).1,
    D.covariant a 1 α _ y.property z.val hz]
  simp [Matrix.one_apply, ite_smul]

/-- Differentiating the scalar orbit identity moves the charge across the time momentum. -/
theorem weak_momentum (W : Wightman o T) (D : WordCharges o T δ δstar Q Qstar)
    (C : CoreLaws o T δ δstar Q Qstar A Astar) (α : Fin 2) (x y : Core T) :
    ⟪ev T x, T.momentum 3 (ev T (A α y))⟫_ℂ =
      ⟪ev T (Astar α x), T.momentum 3 (ev T y)⟫_ℂ := by
  let U := fun (z : Core T) (t : ℝ) => T.poincare (t • EuclideanSpace.single 3 1) 1 (ev T z)
  have hd (u v : Core T) : HasDerivAt (fun t => ⟪ev T u, U v t⟫_ℂ)
      ⟪ev T u, deriv (U v) 0⟫_ℂ 0 := by
    have hv : HasDerivAt (U v) (deriv (U v) 0) 0 :=
      (W.momentum_domain 3 _ v.val.property).hasDerivAt
    have h := (hasDerivAt_const (0 : ℝ) (ev T u)).inner ℂ hv
    rw [inner_zero_left, add_zero] at h
    exact h
  have he := (hd x (A α y)).unique ((hd (Astar α x) y).congr_of_eventuallyEq
    (.of_forall fun t => weak_translate W D C α x y (t • EuclideanSpace.single 3 1)))
  unfold Theory.momentum
  rw [inner_smul_right, inner_smul_right]
  exact congrArg (fun z : ℂ => -I * z) he

/-- Both charges commute with one application of the shifted energy on words. -/
theorem commute (W : Wightman o T) (D : WordCharges o T δ δstar Q Qstar)
    (C : CoreLaws o T δ δstar Q Qstar A Astar) (hE : IsEnergy T E)
    (α : Fin 2) (x y : Core T) (hy : E x.val = y.val) :
    E (A α x).val = (A α y).val ∧ E (Astar α x).val = (Astar α y).val := by
  have he (v : Core T) : (E v.val : T.H) = ev T v + T.momentum 3 (ev T v) := hE _
  have ey : ev T y = ev T x + T.momentum 3 (ev T x) := by
    rw [← he]
    exact congrArg T.domain.subtype hy.symm
  have hd : Dense (Set.range (ev T)) := dense W
  constructor
  · apply Subtype.ext
    apply hd.eq_of_inner_right ℂ
    rintro _ ⟨u, rfl⟩
    change ⟪ev T u, (E (A α x).val : T.H)⟫_ℂ = ⟪ev T u, ev T (A α y)⟫_ℂ
    rw [he, ← C.adjoint, ey, inner_add_right, inner_add_right, C.adjoint, weak_momentum W D C]
  · apply Subtype.ext
    apply hd.eq_of_inner_left ℂ
    rintro _ ⟨u, rfl⟩
    change ⟪(E (Astar α x).val : T.H), ev T u⟫_ℂ = ⟪ev T (Astar α y), ev T u⟫_ℂ
    rw [he, C.adjoint, ey, inner_add_left, inner_add_left, C.adjoint, symmetric C,
      symmetric C, weak_momentum W D C]

/-- A common word represents the energy power before applying either charge. -/
theorem power_word (W : Wightman o T) (D : WordCharges o T δ δstar Q Qstar)
    (C : CoreLaws o T δ δstar Q Qstar A Astar) (hE : IsEnergy T E)
    (α : Fin 2) (k : ℕ) (x : Core T) :
    ∃ y : Core T, (E ^ k) x.val = y.val ∧
      (E ^ k) (A α x).val = (A α y).val ∧ (E ^ k) (Astar α x).val = (Astar α y).val := by
  induction k with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, ha, hb⟩ := ih
    obtain ⟨z, hz⟩ := energy_word W C hE y
    simp only [pow_succ', Module.End.mul_apply, hy, ha, hb]
    exact ⟨z, hz, commute W D C hE α y z hz⟩

end Bound

/-- On words each charge is bounded in every energy norm by twice the next norm. -/
theorem boundNode : BoundNode := by
  intro V _ _ o T δ δstar Q Qstar A Astar E W _ D C hE α k x
  obtain ⟨y, hy, ha, hb⟩ := Bound.power_word W D C hE α k x
  rw [pow_succ', Module.End.mul_apply, hy, ha, hb]
  have h := Bound.one_step C hE α y
  have h₂ : ‖(E y.val : T.H)‖ ≤ 2 * ‖(E y.val : T.H)‖ := by
    rw [two_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  exact ⟨h.1.trans h₂, h.2.trans h₂⟩

end
end TargetReconstruction.Extension
