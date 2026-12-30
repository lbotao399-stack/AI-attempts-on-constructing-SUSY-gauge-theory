import TargetReconstruction.Derivative.Tube
import TargetReconstruction.BoundaryValues.Tensor

/-!
# The field of a derivative

`Derivative`: if the label `dv` belongs to the derivative of the Euclidean correlations in the direction `μ`, then its field is the derivative of
the field. The identity between the correlations holds on the tube, integration by parts gives it for the vacuum expectation values, and the adjoints
of the fields and cyclicity give it on the whole domain.
-/

namespace TargetReconstruction.Deriv
open Complex MeasureTheory Filter Set Paper Wick
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {T : Theory V}

/-- The factor between a Euclidean and a complex derivative. -/
def factor (μ : Fin 4) : ℂ := if μ = 3 then -I else 1

/-- The complex direction `μ` of the point `j`. -/
def unit {k : ℕ} (j : Fin k) (μ : Fin 4) : Fin k → Fin 4 → ℂ := Pi.single j (Pi.single μ 1)

/-- The real direction `μ` of the point `j`. -/
def step {k : ℕ} (j : Fin k) (μ : Fin 4) : Fin k → Space := Pi.single j (EuclideanSpace.single μ 1)

theorem euclidean_update {k : ℕ} (y : Fin k → Space) (j : Fin k) (μ : Fin 4) (t : ℝ) :
    euclidean (Function.update y j (y j + t • EuclideanSpace.single μ 1)) = euclidean y + (t:ℂ) • factor μ • unit j μ := by
  funext i ν
  by_cases hi : i = j
  · subst hi
    by_cases hν : ν = 3 <;> by_cases h : ν = μ <;> by_cases h3 : μ = 3 <;>
      (simp_all [euclidean, factor, unit]; try ring)
  · simp [euclidean, unit, hi]

/-- The label `dv` belongs to the derivative of the correlations in the direction `μ`. -/
def IsDerivative (G : Points V) (μ : Fin 4) (v dv : V) : Prop :=
  ∀ k (j : Fin k) (w : Fin k → V) y, Function.Injective y →
    HasDerivAt (fun t : ℝ => G k (Function.update y j (y j + t • EuclideanSpace.single μ 1)) (Function.update w j v))
      (G k y (Function.update w j dv)) 0

/-- On the tube the function with the label `dv` is a derivative of the function with the label `v`. -/
theorem continued_deriv (W : Wightman o T) (C : Continues T G) {μ : Fin 4} {v dv : V} (h : IsDerivative G μ v dv) {k : ℕ} (j : Fin k)
    (w : Fin k → V) : ∀ z ∈ tube k,
      factor μ * fderiv ℂ (T.continued (Function.update w j v)) z (unit j μ) = T.continued (Function.update w j dv) z := by
  have main := direction_eq (W.analytic (Function.update w j v)) (W.analytic (Function.update w j dv)) (factor μ • unit j μ) ?_
  · intro z hz; rw [← main z hz, map_smul, smul_eq_mul]
  intro y hy
  have inj : Function.Injective y := by
    intro a b ab
    rcases lt_trichotomy a b with l | l | l
    · exact absurd (hy a b l) (by rw [ab]; exact lt_irrefl _)
    · exact l
    · exact absurd (hy b a l) (by rw [ab]; exact lt_irrefl _)
  have d := h k j w y inj
  have dl : HasDerivAt (fun t : ℝ => euclidean y + (t:ℂ) • factor μ • unit j μ) (factor μ • unit j μ) 0 := by
    simpa using ((ofRealCLM.hasDerivAt (x:=(0:ℝ))).smul_const (factor μ • unit j μ)).const_add (euclidean y)
  have m : euclidean y + ((0:ℝ):ℂ) • factor μ • unit j μ ∈ tube k := by simpa using euclidean_tube hy
  have d' := (((W.analytic (Function.update w j v)).differentiableAt (isOpen_tube.mem_nhds m)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    (0:ℝ) dl
  have ev : ∀ᶠ t : ℝ in 𝓝 0, G k (Function.update y j (y j + t • EuclideanSpace.single μ 1)) (Function.update w j v) =
      T.continued (Function.update w j v) (euclidean y + (t:ℂ) • factor μ • unit j μ) := by
    have c : Continuous fun t : ℝ => Function.update y j (y j + t • EuclideanSpace.single μ (1:ℝ)) :=
      continuous_const.update j (by fun_prop)
    refine eventually_of_mem ((isOpen_decreasing.preimage c).mem_nhds (show (0:ℝ) ∈ _ by simpa using hy)) fun t ht => ?_
    rw [← euclidean_update]; exact (C k _ _ ht).symm
  have := (d.congr_of_eventuallyEq (ev.mono fun t h => h.symm)).unique d'
  rw [C k _ y hy, this]
  simp

theorem shifted_add {k : ℕ} (ε : ℝ) (x : Fin k → Space) (j : Fin k) (μ : Fin 4) (t : ℝ) :
    shifted ε (x + t • step j μ) = shifted ε x + (t:ℂ) • unit j μ := by
  funext i ν
  by_cases hi : i = j
  · subst hi
    by_cases h : ν = μ <;> (simp [shifted, unit, step, h]; try ring)
  · simp [shifted, unit, step, hi]

/-- The derivative of a product of test functions of different points. -/
theorem prod_lineDeriv {k : ℕ} (h : Fin k → Test) (j : Fin k) (μ : Fin 4) {f df : Test}
    (hd : ∀ x, df x = fderiv ℝ f x (EuclideanSpace.single μ 1)) (x : Fin k → Space) :
    HasLineDerivAt ℝ (fun x : Fin k → Space => ∏ i, Function.update h j f i (x i)) (∏ i, Function.update h j df i (x i)) x
      (step j μ) := by
  rw [HasLineDerivAt]
  have pu : ∀ (F : Test) (y : Fin k → Space), ∏ i, Function.update h j F i (y i) = F (y j) * ∏ i ∈ Finset.univ.erase j, h i (y i) :=
    fun F y => Boundary.prod_update (fun i (g : Test) => g (y i)) h j F
  simp only [pu]
  have e : ∀ t : ℝ, ∏ i ∈ Finset.univ.erase j, h i ((x + t • step j μ) i) = ∏ i ∈ Finset.univ.erase j, h i (x i) :=
    fun t => Finset.prod_congr rfl fun i hi => by simp [step, Finset.ne_of_mem_erase hi]
  simp only [e]
  refine HasDerivAt.mul_const ?_ _
  have dl : HasDerivAt (fun t : ℝ => (x + t • step j μ : Fin k → Space) j) (EuclideanSpace.single μ 1) 0 := by
    simpa [step] using ((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single μ (1:ℝ))).const_add (x j)
  have := (f.differentiableAt (x := (x + (0:ℝ) • step j μ : Fin k → Space) j)).hasFDerivAt.comp_hasDerivAt (0:ℝ) dl
  simpa [hd, step, Function.comp_def] using this

/-- The vacuum expectation values with the label `dv` at one place are those with the derivative of the test function there. -/
theorem vev_deriv (W : Wightman o T) (C : Continues T G) {μ : Fin 4} {v dv : V} (h : IsDerivative G μ v dv) {f df : Test}
    (hd : ∀ x, df x = fderiv ℝ f x (EuclideanSpace.single μ 1)) {k : ℕ} (j : Fin k) (w : Fin k → V) (g : Fin k → Test) :
    ⟪T.vacuum, T.word (List.ofFn fun i => (Function.update w j dv i, Function.update g j f i)) ⟨T.vacuum,W.vacuum_mem⟩⟫_ℂ =
      -factor μ * ⟪T.vacuum, T.word (List.ofFn fun i => (Function.update w j v i, Function.update g j df i)) ⟨T.vacuum,W.vacuum_mem⟩⟫_ℂ := by
  obtain ⟨i1, l1⟩ := W.boundary (Function.update w j dv) (Function.update g j f)
  obtain ⟨i2, l2⟩ := W.boundary (Function.update w j v) (Function.update g j df)
  obtain ⟨i3, -⟩ := W.boundary (Function.update w j v) (Function.update g j f)
  refine tendsto_nhds_unique l1 ((l2.const_mul (-factor μ)).congr' ?_)
  refine eventually_mem_nhdsWithin.mono fun ε (ε0 : 0 < ε) => ?_
  have eq : ∀ x : Fin k → Space, T.continued (Function.update w j dv) (shifted ε x) =
      factor μ * fderiv ℂ (T.continued (Function.update w j v)) (shifted ε x) (unit j μ) :=
    fun x => (continued_deriv W C h j w _ (shifted_mem x ε0)).symm
  have dW : ∀ x : Fin k → Space, HasLineDerivAt ℝ (fun x => factor μ * T.continued (Function.update w j v) (shifted ε x))
      (T.continued (Function.update w j dv) (shifted ε x)) x (step j μ) := by
    intro x
    rw [eq, HasLineDerivAt]
    refine HasDerivAt.const_mul _ ?_
    simp only [shifted_add]
    have dl : HasDerivAt (fun t : ℝ => shifted ε x + (t:ℂ) • unit j μ) (unit j μ) 0 := by
      simpa using ((ofRealCLM.hasDerivAt (x:=(0:ℝ))).smul_const (unit j μ)).const_add (shifted ε x)
    have m : shifted ε x + ((0:ℝ):ℂ) • unit j μ ∈ tube k := by simpa using shifted_mem x ε0
    have := (((W.analytic (Function.update w j v)).differentiableAt (isOpen_tube.mem_nhds m)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      (0:ℝ) dl
    simpa [Function.comp_def] using this
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (Fin k → Space)))
    (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun x : Fin k → Space => ∏ i, Function.update g j f i (x i)) (f' := fun x => ∏ i, Function.update g j df i (x i))
    (g := fun x => factor μ * T.continued (Function.update w j v) (shifted ε x))
    (g' := fun x => T.continued (Function.update w j dv) (shifted ε x)) (v := step j μ)
    (((i2 ε ε0).const_mul (factor μ)).congr (Eventually.of_forall fun x => by simp; ring)) (i1 ε ε0)
    (((i3 ε ε0).const_mul (factor μ)).congr (Eventually.of_forall fun x => by simp; ring))
    (fun x _ => prod_lineDeriv g j μ hd x) (fun x _ => dW x)
  simp only [ContinuousLinearMap.mul_apply'] at key
  change -factor μ * _ = ∫ x : Fin k → Space, _
  rw [key, neg_mul, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-! ## Words -/

omit [AddCommGroup V] [Module ℂ V] in
theorem word_append (a b : List (V × Test)) (ψ : T.domain) : T.word (a ++ b) ψ = T.word a (T.word b ψ) := by
  simp [Theory.word, List.foldr_append]

omit [AddCommGroup V] [Module ℂ V] in
theorem word_smul (a : List (V × Test)) (c : ℂ) (ψ : T.domain) : T.word a (c • ψ) = c • T.word a ψ := by
  induction a with
  | nil => rfl
  | cons e a ih => change T.field e.1 e.2 (T.word a _) = c • T.field e.1 e.2 (T.word a _); rw [ih, map_smul]

theorem ofFn_set {α : Type*} (l : List α) (n : ℕ) (hn : n < l.length) (x : α) (u : Fin l.length → α)
    (h : ∀ i, u i = if i = ⟨n,hn⟩ then x else l.get i) : List.ofFn u = l.set n x := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, h, List.getElem_set]
  by_cases hi : n = i
  · subst hi; simp
  · rw [if_neg hi, if_neg (by simpa [Fin.ext_iff] using Ne.symm hi)]; rfl

/-- `vev_deriv` for words that are given as lists. -/
theorem vev_list (W : Wightman o T) (C : Continues T G) {μ : Fin 4} {v dv : V} (h : IsDerivative G μ v dv) {f df : Test}
    (hd : ∀ x, df x = fderiv ℝ f x (EuclideanSpace.single μ 1)) (a b : List (V × Test)) :
    ⟪T.vacuum, T.word a (T.field dv f (T.word b ⟨T.vacuum,W.vacuum_mem⟩))⟫_ℂ =
      -factor μ * ⟪T.vacuum, T.word a (T.field v df (T.word b ⟨T.vacuum,W.vacuum_mem⟩))⟫_ℂ := by
  let l := a ++ (v,f) :: b
  have hn : a.length < l.length := by simp [l]
  have key := vev_deriv W C h hd ⟨a.length,hn⟩ (fun i => (l.get i).1) fun i => (l.get i).2
  have set : ∀ x : V × Test, l.set a.length x = a ++ x :: b := fun x => by simp [l]
  rw [ofFn_set l a.length hn (dv,f), ofFn_set l a.length hn (v,df), set, set, word_append, word_append] at key
  · exact key
  all_goals
    intro i
    by_cases hi : i = ⟨a.length,hn⟩
    · subst hi; simp
    · simp [hi]

theorem exists_conj_test (f : Test) : ∃ g : Test, ∀ x, g x = conj (f x) :=
  ⟨SchwartzMap.postcompCLM (𝕜 := ℝ) conjCLE.toContinuousLinearMap f, fun _ => rfl⟩

/-- A word has an adjoint word. -/
theorem word_adjoint (W : Wightman o T) (a : List (V × Test)) :
    ∃ a', ∀ ψ χ : T.domain, ⟪(T.word a ψ : T.H), χ⟫_ℂ = ⟪(ψ:T.H), T.word a' χ⟫_ℂ := by
  induction a with
  | nil => exact ⟨[], fun _ _ => rfl⟩
  | cons e a ih =>
    obtain ⟨a', h⟩ := ih
    obtain ⟨g, hg⟩ := exists_conj_test e.2
    refine ⟨a' ++ [(o.star e.1,g)], fun ψ χ => ?_⟩
    rw [word_append]
    exact (W.adjoint e.1 e.2 g _ χ hg).trans (h ψ _)

/-- A vector that is orthogonal to all words is zero. -/
theorem eq_of_words (W : Wightman o T) {ψ χ : T.domain}
    (h : ∀ a, ⟪(T.word a ⟨T.vacuum,W.vacuum_mem⟩ : T.H), ψ⟫_ℂ = ⟪(T.word a ⟨T.vacuum,W.vacuum_mem⟩ : T.H), χ⟫_ℂ) : ψ = χ := by
  refine Subtype.ext (W.cyclic.eq_of_inner_right (𝕜 := ℂ) fun x hx => ?_)
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a
  | zero => simp
  | add x y _ _ hx hy => simp only [inner_add_left, hx, hy]
  | smul c x _ hx => rw [inner_smul_left, inner_smul_left, hx]

end

end Deriv

open Deriv in
/-- **R1, derivatives.** -/
theorem derivative : Derivative := by
  intro V _ _ o G T _ W C μ v dv h f df hd
  obtain ⟨g, hg⟩ := exists_conj_test f
  obtain ⟨dg, hdg⟩ := exists_conj_test df
  have hc : (if μ = 3 then Complex.I else -1 : ℂ) = -factor μ := by unfold factor; split_ifs <;> simp
  rw [hc]
  -- on words the two operators agree
  have words : ∀ b, T.field dv f (T.word b ⟨T.vacuum,W.vacuum_mem⟩) = (-factor μ) • T.field v df (T.word b ⟨T.vacuum,W.vacuum_mem⟩) := by
    intro b
    refine eq_of_words W fun a => ?_
    obtain ⟨a', ha⟩ := word_adjoint W a
    rw [ha, ha, word_smul, Submodule.coe_smul, inner_smul_right]
    exact vev_list W C h hd a' b
  -- hence their adjoints agree
  have adj : ∀ χ, T.field (o.star dv) g χ = (starRingEnd ℂ (-factor μ)) • T.field (o.star v) dg χ := by
    intro χ
    refine eq_of_words W fun a => ?_
    rw [← W.adjoint dv f g _ χ hg, words, Submodule.coe_smul, inner_smul_left, W.adjoint v df dg _ χ hdg, Submodule.coe_smul, inner_smul_right]
  refine LinearMap.ext fun ψ => eq_of_words W fun a => ?_
  rw [← inner_conj_symm, W.adjoint dv f g ψ _ hg, adj, LinearMap.smul_apply, Submodule.coe_smul, Submodule.coe_smul, inner_smul_right,
    inner_smul_right, ← W.adjoint v df dg ψ _ hdg, map_mul, inner_conj_symm, Complex.conj_conj]

end TargetReconstruction
