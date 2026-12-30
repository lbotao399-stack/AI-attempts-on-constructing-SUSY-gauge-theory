import TargetReconstruction.WickClause.Tube

/-!
# Translation invariance of the continued functions

The vacuum expectation values of `Paper.IsWightman` do not change under translations. By boundary uniqueness the functions `continued` depend only
on differences in the time direction, also for complex translations.
-/

namespace TargetReconstruction.Wick
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

theorem lorentz_one : lorentz 1 = 1 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [lorentz, metric, sigma, pauli, trace_fin_two]

theorem spinor_one : spinor 1 = 1 := by
  simp [spinor]

theorem covariance_one (l m : Field) : covariance 1 l m = if l = m then 1 else 0 := by
  cases l <;> cases m <;> simp only [covariance, inv_one, spinor_one, lorentz_one, Matrix.one_apply, Field.bilinear.injEq, Field.strength.injEq,
    reduceCtorEq, if_false]
  rename_i ρ σ α ρ' σ' β
  by_cases h1 : ρ = ρ' <;> by_cases h2 : σ = σ' <;> by_cases h3 : α = β <;> simp [h1, h2, h3, Ne.symm]

variable {T : QuantumTheory}

/-- The vacuum as an element of the domain. -/
def vac (hT : IsWightman T) : T.domain := ⟨T.vacuum, hT.vacuum_mem⟩

/-- The vacuum expectation value of a word. -/
def vev (hT : IsWightman T) {k : ℕ} (l : Fin k → Field) (h : Fin k → Test) : ℂ :=
  ⟪T.vacuum, (T.word (List.ofFn fun j => (l j, h j)) (vac hT) : T.H)⟫_ℂ

/-- A translation moves one field. -/
theorem translate_field (hT : IsWightman T) (a : Space) (l : Field) (f : Test) {ψ χ : T.domain} (h : T.poincare a 1 ψ = χ) :
    T.poincare a 1 (T.field l f ψ) = T.field l (f.compSubConstCLM ℂ a) χ := by
  rw [hT.covariant a 1 l f (f.compSubConstCLM ℂ a) ψ χ (fun x => ?_) h]
  · simp only [covariance_one, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · rw [lorentz_one, SchwartzMap.compSubConstCLM_apply, Matrix.one_mulVec]
    simp

/-- A translation moves the word and fixes the vacuum. -/
theorem translate_word (hT : IsWightman T) (a : Space) (w : List (Field × Test)) :
    T.poincare a 1 (T.word w (vac hT)) = T.word (w.map fun e => (e.1, e.2.compSubConstCLM ℂ a)) (vac hT) := by
  induction w with
  | nil => exact hT.vacuum_invariant a 1
  | cons e w ih => exact translate_field hT a e.1 e.2 ih

theorem vev_translate (hT : IsWightman T) (a : Space) {k : ℕ} (l : Fin k → Field) (h : Fin k → Test) :
    vev hT l (fun j => (h j).compSubConstCLM ℂ a) = vev hT l h := by
  have e := translate_word hT a (List.ofFn fun j => (l j, h j))
  rw [List.map_ofFn] at e
  have i := (T.poincare a 1).inner_map_map T.vacuum (T.word (List.ofFn fun j => (l j, h j)) (vac hT) : T.H)
  rw [hT.vacuum_invariant, e] at i
  exact i

variable {k : ℕ}

/-- All points moved by the same complex time. -/
def up (c : ℂ) (z : Fin k → Fin 4 → ℂ) : Fin k → Fin 4 → ℂ := fun j μ => z j μ + if μ = 3 then c else 0

theorem up_mem {c : ℂ} {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tube k) : up c z ∈ tube k := by
  intro i j ij
  simpa only [up, add_sub_add_right_eq_sub] using hz i j ij

theorem up_shifted (t ε : ℝ) (x : Fin k → Space) :
    up t (shifted ε x) = shifted ε (x + fun _ => t • EuclideanSpace.single 3 1) := by
  funext j μ
  by_cases h : μ = 3
  · subst h; simp [up, shifted]; ring
  · simp [up, shifted, h]

/-- **Translation invariance in time**, real and complex. -/
theorem continued_up (hT : IsWightman T) (l : Fin k → Field) (c : ℂ) {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tube k) :
    T.continued l (up c z) = T.continued l z := by
  have du : ∀ t : ℂ, Differentiable ℂ (up (k:=k) t) := fun t => differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => by
    unfold up; fun_prop
  have real : ∀ t : ℝ, ∀ z ∈ tube k, T.continued l (up t z) - T.continued l z = 0 := by
    intro t
    refine tube_zero (((hT.analytic l).comp (du t).differentiableOn fun z hz => up_mem hz).sub (hT.analytic l)) fun h _ => ?_
    set a : Space := t • EuclideanSpace.single 3 1 with ha
    have b := hT.boundary l h
    have b' := hT.boundary l fun j => (h j).compSubConstCLM ℂ a
    have lim := b'.2.sub b.2
    have z0 : ⟪T.vacuum, (T.word (List.ofFn fun j => (l j, (h j).compSubConstCLM ℂ a)) ⟨T.vacuum, hT.vacuum_mem⟩ : T.H)⟫_ℂ =
        ⟪T.vacuum, (T.word (List.ofFn fun j => (l j, h j)) ⟨T.vacuum, hT.vacuum_mem⟩ : T.H)⟫_ℂ := vev_translate hT a l h
    rw [z0, sub_self] at lim
    refine lim.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    have m : ∀ x : Fin k → Space, (∏ j, (h j).compSubConstCLM ℂ a (x j + a)) * T.continued l (shifted ε (x + fun _ => a)) =
        (∏ j, h j (x j)) * T.continued l (up t (shifted ε x)) := fun x => by
      simp only [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, up_shifted, ← ha]
    have i := (b'.1 ε hε).comp_add_right (fun _ => a)
    have e := integral_add_right_eq_self (μ := volume)
      (fun x : Fin k → Space => (∏ j, (h j).compSubConstCLM ℂ a (x j)) * T.continued l (shifted ε x)) (fun _ => a)
    simp only [Pi.add_apply, m] at i e
    rw [← e, ← integral_sub i (b.1 ε hε)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [mul_sub])
  have d : DifferentiableOn ℂ (fun c => T.continued l (up c z) - T.continued l z) univ := by
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    refine (hT.analytic l).comp (f := fun c => up c z) (Differentiable.differentiableOn ?_) fun c _ => up_mem hz
    refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
    unfold up; split_ifs <;> fun_prop
  exact sub_eq_zero.mp (zero_of_real isOpen_univ isPreconnected_univ (mem_univ _) d (fun t => real t z hz) c (mem_univ _))

end
end TargetReconstruction.Wick
