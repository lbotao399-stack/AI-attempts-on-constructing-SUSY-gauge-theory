import LatticeGap.Checks.Dim
import LatticeGap.Checks.Color

/-! The color singlet `Σ_a ψ_0^a ψ_1^a` is a label of dimension three and not a free equation.
Below dimension three there are no labels. -/

noncomputable section
open scoped BigOperators ContDiff
open XuGap.ActualFiniteSU2OverlapU01

namespace LatticeGap

/-- `Σ_a X_α^a X_β^a`. -/
def singletRaw (α β : Fin 4) : Raw := ∑ a : Fin 3, word [(.gluino [] α, a), (.gluino [] β, a)]

theorem singletRaw_mem (α β : Fin 4) : singletRaw α β ∈ polyDim 6 := by
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨_, by simp, ?_, rfl⟩, fun u => ?_⟩
  · simp [wordWeight, Letter.weight]
  · have h : ∀ b c : Fin 3, ∑ a, (adjColor u a b : ℂ) * (adjColor u a c : ℂ) =
        if b = c then 1 else 0 := fun b c => by
      have := congrArg (fun x : ℝ => (x : ℂ)) (adj_orthogonal u b c)
      push_cast at this
      rw [this]
      split_ifs <;> simp
    simp only [singletRaw, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, map_sum, map_mul, turn, FreeAlgebra.lift_ι_apply]
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]

def singlet (α β : Fin 4) : Label :=
  ⟨classicalZero.mkQ (singletRaw α β),
    labelsUpTo_le 6 (Submodule.mem_map_of_mem (singletRaw_mem α β))⟩

theorem singlet_mem (α β : Fin 4) : singlet α β ∈ Label.dim 6 :=
  Submodule.mem_map_of_mem (singletRaw_mem α β)

/-- No gauge field, and two constant gluinos of the same color with spins 0 and 1. -/
def constants : Smooth where
  A _ _ _ := 0
  A_smooth _ := contDiff_const
  size := 2
  ψ k α _ a := if a = 0 ∧ α.val = k.val then 1 else 0
  ψ_smooth _ _ := contDiff_const

theorem constants_free : constants.Free where
  radial x a := by simp [constants]
  maxwell ν x := by simp [constants, partialD]
  dirac k α x := by simp [constants, partialD]

theorem two_forms : ExteriorAlgebra.ι ℂ (Pi.single 0 1 : Fin 2 → ℂ) *
    ExteriorAlgebra.ι ℂ (Pi.single 1 1 : Fin 2 → ℂ) ≠ 0 := by
  intro h
  let f : ∀ i, (Fin 2 → ℂ) [⋀^Fin i]→ₗ[ℂ] ℂ :=
    Function.update (fun _ => 0) 2 Matrix.detRowAlternating
  have h1 := ExteriorAlgebra.liftAlternating_apply_ιMulti f
    (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → ℂ)
  rw [ExteriorAlgebra.ιMulti_apply] at h1
  have h2 : f 2 = Matrix.detRowAlternating := Function.update_self _ _ _
  have h3 : Matrix.detRowAlternating (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → ℂ) =
      (1 : ℂ) := by
    change Matrix.det (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → ℂ) = 1
    rw [Matrix.det_fin_two]
    simp
  rw [h2, h3] at h1
  simp [List.ofFn_succ, h] at h1

theorem singlet_eval : constants.eval (singlet 0 1).1 ≠ 0 := by
  have h : constants.eval (singlet 0 1).1 = constants.value (singletRaw 0 1) :=
    Submodule.liftQ_apply _ _ _
  rw [h]
  have e : constants.value (singletRaw 0 1) =
      ExteriorAlgebra.ι ℂ (Pi.single 0 1 : Fin 2 → ℂ) *
        ExteriorAlgebra.ι ℂ (Pi.single 1 1 : Fin 2 → ℂ) := by
    have h0 : ∀ α : Fin 2, ∀ a : Fin 3,
        constants.factor (.gluino [] (Fin.castLE (by norm_num) α), a) =
          if a = 0 then ExteriorAlgebra.ι ℂ (Pi.single α 1 : Fin 2 → ℂ) else 0 := by
      intro α a
      split_ifs with ha
      · refine congrArg (ExteriorAlgebra.ι ℂ) (funext fun k : Fin 2 => ?_)
        change (if a = 0 ∧ α.val = k.val then (1 : ℂ) else 0) = _
        fin_cases α <;> fin_cases k <;> simp [ha]
      · refine (congrArg (ExteriorAlgebra.ι ℂ) (funext fun k : Fin 2 => ?_)).trans (map_zero _)
        simp [Smooth.covs, constants, ha]
    have h1 := h0 0
    have h2 := h0 1
    simp only [singletRaw, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, map_sum, map_mul, Smooth.value, FreeAlgebra.lift_ι_apply]
    rw [Finset.sum_eq_single 0]
    · exact congrArg₂ (· * ·) ((h1 0).trans (if_pos rfl)) ((h2 0).trans (if_pos rfl))
    · intro a _ ha
      exact (congrArg₂ (· * ·) ((h1 a).trans (if_neg ha)) ((h2 a).trans (if_neg ha))).trans
        (mul_zero _)
    · simp
  rw [e]
  exact two_forms

theorem singlet_not_freeNull : singlet 0 1 ∉ freeNull := fun h =>
  singlet_eval ((Submodule.mem_iInf _).1 h ⟨constants, constants_free⟩)

theorem bilinear : ∃ V ∈ Label.dim 6, V ∉ freeNull :=
  ⟨_, singlet_mem 0 1, singlet_not_freeNull⟩

/-! ## Below dimension three -/

theorem raw_five (P : Raw) (h : P ∈ rawDim 5) :
    P + turn (halfTurn 0) P + turn (halfTurn 1) P + turn (halfTurn 2) P = 0 := by
  let F : Raw →ₗ[ℂ] Raw := LinearMap.id + (turn (halfTurn 0)).toLinearMap +
    (turn (halfTurn 1)).toLinearMap + (turn (halfTurn 2)).toLinearMap
  change P ∈ LinearMap.ker F
  refine (Submodule.span_le.2 ?_ : rawDim 5 ≤ LinearMap.ker F) h
  rintro _ ⟨l, h0, h1, rfl⟩
  match l, h0, h1 with
  | [(x, a)], _, _ =>
    have t : ∀ c, turn (halfTurn c) (FreeAlgebra.ι ℂ (x, a)) =
        (if a = c then (1 : ℂ) else -1) • FreeAlgebra.ι ℂ (x, a) := by
      intro c
      simp only [turn, FreeAlgebra.lift_ι_apply, adj_halfTurn]
      rw [Finset.sum_eq_single a]
      · split_ifs <;> simp_all
      · intro b _ hb
        rw [if_neg hb.symm]; simp
      · simp
    change word [(x, a)] + turn _ (word [(x, a)]) + turn _ (word [(x, a)]) +
      turn _ (word [(x, a)]) = 0
    simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, t]
    fin_cases a <;> simp
  | p :: q :: l, _, h1 =>
    have := p.1.three_le
    have := q.1.three_le
    simp only [wordWeight, List.map_cons, List.sum_cons] at h1
    omega

theorem polyDim_five : polyDim 5 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun P hP => ?_
  have h := raw_five P hP.1
  rw [hP.2, hP.2, hP.2] at h
  have h4 : (4 : ℂ) • P = 0 := by rw [← h]; module
  exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

theorem labelsUpTo_five : labelsUpTo 5 = ⊥ := by rw [labelsUpTo, polyDim_five, Submodule.map_bot]

theorem labelDim_five : Label.dim 5 = ⊥ := by
  rw [Label.dim, labelsUpTo_five, Submodule.comap_bot, Submodule.ker_subtype]

end LatticeGap
