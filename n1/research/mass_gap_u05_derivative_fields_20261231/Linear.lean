import LatticeDag.Ordered.Root

/-! # Small linear systems and cofinal fits -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}

section
open Module
variable {X I : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-! A sharp finite witness for compatibility of arbitrarily many scalar readings. -/

/-- Pick the probes before the candidate. One extra row accounts for the prescribed readings. -/
theorem determining (q : I → Dual ℂ X) (b : I → ℂ) :
    ∃ (m : ℕ) (u : Fin m → I), m ≤ finrank ℂ X + 1 ∧ Injective u ∧
      ∀ x : X, (∀ j, q (u j) x = b (u j)) → ∀ i, q i x = b i := by
  classical
  let r : I → Dual ℂ X × ℂ := fun i => (q i, b i)
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℂ r
  letI : Finite κ := hi.finite
  letI := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, a ∘ e, ?_, ha.comp e.injective, ?_⟩
  · have hd : finrank ℂ (Dual ℂ X) = finrank ℂ X := by
      change finrank ℂ (X →ₗ[ℂ] ℂ) = _
      simp [finrank_linearMap ℂ ℂ X ℂ]
    simpa only [finrank_prod, hd, finrank_self] using hi.fintype_card_le_finrank
  intro x hx i
  let f : Dual ℂ X × ℂ →ₗ[ℂ] ℂ :=
    (Dual.eval ℂ X x).comp (LinearMap.fst ℂ _ _) - LinearMap.snd ℂ _ _
  have hs' : Submodule.span ℂ (Set.range r) ≤ LinearMap.ker f := by
    rw [← hs, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨l, rfl⟩ := e.surjective j
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hx l))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp
    (hs' (Submodule.subset_span (Set.mem_range_self i))))

theorem compatible_iff (q : I → Dual ℂ X) (b : I → ℂ) :
    (∃ x, ∀ i, q i x = b i) ↔
      ∀ m ≤ finrank ℂ X + 1, ∀ u : Fin m → I, Injective u →
        ∃ x, ∀ j, q (u j) x = b (u j) := by
  constructor
  · rintro ⟨x, hx⟩ m _ u _
    exact ⟨x, fun j => hx (u j)⟩
  intro h
  obtain ⟨m, u, hm, hu, h'⟩ := determining q b
  obtain ⟨x, hx⟩ := h m hm u hu
  exact ⟨x, h' x hx⟩

end

/-! The universal bound cannot be reduced, even in dimension zero. -/

/-- Every proper list of rows can pass, even though the augmented system fails. -/
theorem sharp (d : ℕ) :
    ∃ (q : Option (Fin d) → Module.Dual ℂ (Fin d → ℂ)) (b : Option (Fin d) → ℂ),
      (∀ m ≤ d, ∀ u : Fin m → Option (Fin d), ∃ x, ∀ j, q (u j) x = b (u j)) ∧
        ¬ ∃ x, ∀ i, q i x = b i := by
  classical
  let q : Option (Fin d) → Module.Dual ℂ (Fin d → ℂ)
    | none => ∑ j : Fin d, LinearMap.proj j
    | some j => LinearMap.proj j
  let b : Option (Fin d) → ℂ
    | none => 1
    | some _ => 0
  refine ⟨q, b, ?_, ?_⟩
  · intro m hm u
    have hu : ¬ Surjective u := by
      intro h
      have h' := Fintype.card_le_of_surjective u h
      simp only [Fintype.card_option, Fintype.card_fin] at h'
      omega
    unfold Surjective at hu
    push_neg at hu
    obtain ⟨i, hi⟩ := hu
    cases i with
    | none =>
      refine ⟨0, fun j => ?_⟩
      cases h : u j with
      | none => exact (hi j h).elim
      | some k => exact map_zero _
    | some i =>
      refine ⟨Pi.single i 1, fun j => ?_⟩
      cases h : u j with
      | none => simp [q, b, LinearMap.sum_apply, Pi.single_apply]
      | some k =>
        have hne : k ≠ i := fun e => hi j (h.trans (congrArg some e))
        exact (Pi.single_eq_of_ne hne 1)
  rintro ⟨x, hx⟩
  have e : x = 0 := funext fun j => hx (some j)
  have h0 : q none x = 1 := hx none
  exact zero_ne_one (by simpa only [e, map_zero] using h0)

section
open Module
variable {X I : Type} [AddCommGroup X] [Module ℂ X]
open LatticeDag.Xi
variable {q : I → Dual ℂ X} {b : I → ℂ}
variable {R₀ : I → X → ℕ → ℕ → ℂ} {T : I → ℕ → ℕ → ℂ}
variable {m r : ℕ}

/-! Simultaneous finite lattice fitting on a cofinal family of boxes. -/

/-- A single list of probes. The fixed columns can depend on the list. The coefficients
can depend on the tolerance and both cutoffs. They must work on every row at once. -/
def LocalFit (R₀ : I → X → ℕ → ℕ → ℂ) (T : I → ℕ → ℕ → ℂ) (u : Fin m → I) : Prop :=
  ∃ (r : ℕ) (w : Fin r → X) (C : ℝ), 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
    ∃ᶠ i in atTop, ∃ᶠ N in atTop, ∃ c : Fin r → ℂ, (∑ a, ‖c a‖) ≤ C ∧
      ∀ j, ‖T (u j) i N - ∑ a, c a * R₀ (u j) (w a) i N‖ < δ

def FiniteFit (R₀ : I → X → ℕ → ℕ → ℂ) (T : I → ℕ → ℕ → ℂ) : Prop :=
  ∀ m ≤ finrank ℂ X + 1, ∀ u : Fin m → I, Injective u → LocalFit R₀ T u

/-- A fixed finite set of limits can be used at one pair of cutoffs in the required order. -/
theorem together {A : Type*} [Finite A] {F : A → ℕ → ℕ → ℂ} (h : ∀ a, Tiny (F a))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ a, ‖F a i N‖ < δ := by
  simp only [eventually_all]
  exact fun a => h a δ hd

theorem fit_of_tiny (x : X) (h : ∀ t, Tiny fun i N => T t i N - R₀ t x i N) :
    FiniteFit R₀ T := by
  intro m _ u _
  refine ⟨1, fun _ => x, 1, zero_le_one, fun δ hd => ?_⟩
  apply Eventually.frequently
  filter_upwards [together (fun j => h (u j)) hd] with i hi
  apply Eventually.frequently
  filter_upwards [hi] with N hN
  refine ⟨fun _ => 1, by simp, fun j => ?_⟩
  simpa using hN j

/-! Uniform control for varying coefficients on a fixed finite column family. -/

theorem error_bound (q : Dual ℂ X) (b t : ℂ) (a c : Fin r → ℂ) (w : Fin r → X)
    {δ C : ℝ} (hd : 0 < δ) (hc : (∑ l, ‖c l‖) ≤ C) (ht : ‖t - b‖ < δ)
    (ha : ∀ l, ‖a l - q (w l)‖ < δ) (he : ‖t - ∑ l, c l * a l‖ < δ) :
    ‖b - q (∑ l, c l • w l)‖ < (C + 2) * δ := by
  have h : ‖∑ l, c l * (a l - q (w l))‖ ≤ C * δ := calc
    _ ≤ ∑ l, ‖c l * (a l - q (w l))‖ := norm_sum_le _ _
    _ ≤ ∑ l, ‖c l‖ * δ := Finset.sum_le_sum fun l _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ha l).le (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hc hd.le
  have hq : b - q (∑ l, c l • w l) = (b - t) + (t - ∑ l, c l * a l) +
      ∑ l, c l * (a l - q (w l)) := by
    simp only [map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hq, show (C + 2) * δ = δ + δ + C * δ by ring]
  have hb : ‖b - t‖ < δ := by rwa [norm_sub_rev]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le
    ((norm_add_le _ _).trans_lt (add_lt_add hb he)) h)

/-! Transport the cofinal finite fits to arbitrarily accurate limiting fits. -/

theorem approx (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t)
    {u : Fin m → I} (h : LocalFit R₀ T u) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, ∀ j, ‖b (u j) - q (u j) x‖ < ε := by
  obtain ⟨r, w, C, hc, h⟩ := h
  let δ := ε / (C + 2)
  have hp : 0 < C + 2 := by positivity
  have hd : 0 < δ := div_pos hε hp
  have hδ : (C + 2) * δ = ε := mul_div_cancel₀ ε hp.ne'
  have h₁ := together (fun z : Fin m × Fin r => hq (u z.1) (w z.2)) hd
  have h₂ := together (fun j => hb (u j)) hd
  obtain ⟨i, ⟨hi, ha⟩, ht⟩ := (((h δ hd).and_eventually h₁).and_eventually h₂).exists
  obtain ⟨N, ⟨⟨c, hC, he⟩, ha'⟩, ht'⟩ := ((hi.and_eventually ha).and_eventually ht).exists
  refine ⟨∑ l, c l • w l, fun j => ?_⟩
  exact (error_bound (q (u j)) (b (u j)) (T (u j) i N)
    (fun l => R₀ (u j) (w l) i N) c w hd hC (ht' j) (fun l => ha' (j,l)) (he j)).trans_eq hδ

/-! From cofinal finite fits to one exact label, and conversely. -/

theorem solve_local (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) {u : Fin m → I}
    (h : LocalFit R₀ T u) : ∃ x, ∀ j, q (u j) x = b (u j) := by
  let f : X →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun j => q (u j)
  have hmem : b ∘ u ∈ closure (LinearMap.range f : Set (Fin m → ℂ)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨x, hx⟩ := approx hq hb h he
    exact ⟨f x, ⟨x, rfl⟩, by rw [dist_eq_norm, pi_norm_lt_iff he]; exact hx⟩
  rw [(LinearMap.range f).closed_of_finiteDimensional.closure_eq] at hmem
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, congrFun hx⟩

theorem finite_fit_iff [FiniteDimensional ℂ X]
    (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) :
    FiniteFit R₀ T ↔ ∃ x, ∀ t, q t x = b t := by
  constructor
  · intro h
    apply (compatible_iff q b).mpr
    exact fun m hm u hu => solve_local hq hb (h m hm u hu)
  rintro ⟨x, hx⟩
  apply fit_of_tiny x
  intro t
  apply ((hb t).add (hq t x).neg).congr
  intro i N
  rw [hx t]
  ring

/-! A normalized finite obstruction to the prescribed readings. -/

theorem expand (g : Dual ℂ (Fin m → ℂ)) (y : Fin m → ℂ) :
    ∑ j, g (Pi.single j 1) * y j = g y := by
  have e : ∑ j, y j • (Pi.single j 1 : Fin m → ℂ) = y := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [← e, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem separate (f : X →ₗ[ℂ] (Fin m → ℂ)) (y : Fin m → ℂ)
    (h : y ∉ LinearMap.range f) :
    ∃ c : Fin m → ℂ, (∀ x, ∑ j, c j * f x j = 0) ∧ ∑ j, c j * y j = 1 := by
  obtain ⟨g, hg, e⟩ := Submodule.exists_dual_map_eq_bot_of_nmem h inferInstance
  let a : Dual ℂ (Fin m → ℂ) := (g y)⁻¹ • g
  refine ⟨fun j => a (Pi.single j 1), ?_, ?_⟩
  · intro x
    have h₀ : g (f x) ∈ (LinearMap.range f).map g :=
      ⟨f x, ⟨x, rfl⟩, rfl⟩
    rw [e, Submodule.mem_bot] at h₀
    rw [expand, show a (f x) = (g y)⁻¹ * g (f x) by rfl, h₀, mul_zero]
  rw [expand]
  exact inv_mul_cancel₀ hg

/-! At most d+1 distinct probes suffice to refute compatibility. -/

/-- Finite certificates are complex linear combinations, without conjugation. -/
def Witness (q : I → Dual ℂ X) (b : I → ℂ) : Prop :=
  ∃ (m : ℕ) (u : Fin m → I) (c : Fin m → ℂ),
    m ≤ finrank ℂ X + 1 ∧ Injective u ∧ (∀ x, ∑ j, c j * q (u j) x = 0) ∧
      ∑ j, c j * b (u j) = 1

theorem obstruction_iff [FiniteDimensional ℂ X] :
    Witness q b ↔ ¬ ∃ x, ∀ t, q t x = b t := by
  constructor
  · rintro ⟨m, u, c, -, -, hc, e⟩ ⟨x, hx⟩
    have h := hc x
    simp only [hx, e] at h
    exact one_ne_zero h
  intro h
  obtain ⟨m, u, hm, hu, hd⟩ := determining q b
  let f : X →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun j => q (u j)
  have h' : b ∘ u ∉ LinearMap.range f := by
    rintro ⟨x, hx⟩
    exact h ⟨x, hd x (congrFun hx)⟩
  obtain ⟨c, hc, e⟩ := separate f _ h'
  exact ⟨m, u, c, hm, hu, hc, e⟩

end

#print axioms DerivativeFields.determining
#print axioms DerivativeFields.compatible_iff
#print axioms DerivativeFields.sharp
#print axioms DerivativeFields.LocalFit
#print axioms DerivativeFields.FiniteFit
#print axioms DerivativeFields.together
#print axioms DerivativeFields.fit_of_tiny
#print axioms DerivativeFields.error_bound
#print axioms DerivativeFields.approx
#print axioms DerivativeFields.solve_local
#print axioms DerivativeFields.finite_fit_iff
#print axioms DerivativeFields.expand
#print axioms DerivativeFields.separate
#print axioms DerivativeFields.Witness
#print axioms DerivativeFields.obstruction_iff

end DerivativeFields
end
