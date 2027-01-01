import WardInterpolation.Canonical

/-!
# Choosing a nonzero current by relative errors

The physical input row may change with both questions and the tolerance.
Errors are measured relative to the larger of the two coefficients.
The two charts are used in the proof only.
-/

noncomputable section
open Filter Module GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open scoped Topology Matrix
set_option maxHeartbeats 1000000

namespace WardInterpolation.Native

section Algebra

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem relax (a : V →ₗ[ℂ] (Site → E)) (b : Site → E) {ε η : ℝ}
    (h : closeAt a b ε) (hle : ε ≤ η) : closeAt a b η := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.mono fun _ hi => hi.trans_le hle⟩

/-- Rescale the approximating label and all its vacuum scalars together. -/
theorem divide_fit (a : V →ₗ[ℂ] (Site → E)) (b c : Site → E) (s t : ℂ)
    (hs : s ≠ 0) {ε : ℝ} (h : closeAt a (s • b + t • c) (‖s‖ * ε)) :
    closeAt a (b + (s⁻¹ * t) • c) ε := by
  obtain ⟨x, hx⟩ := h
  refine ⟨s⁻¹ • x, ?_⟩
  have e : s • ((b + (s⁻¹ * t) • c) - a (s⁻¹ • x)) = (s • b + t • c) - a x := by
    rw [smul_sub, smul_add, map_smul, smul_smul, smul_smul,
      mul_inv_cancel_left₀ hs, mul_inv_cancel₀ hs, one_smul]
  filter_upwards [hx] with i hi
  change ‖((s • b + t • c) - a x) i‖ < ‖s‖ * ε at hi
  rw [← e, Pi.smul_apply, norm_smul] at hi
  exact lt_of_mul_lt_mul_left hi (norm_nonneg s)

/-- All coefficient pairs with an exact fit on one question form a
linear subspace, even when individual columns are unbounded arrays. -/
def allowed (a : V →ₗ[ℂ] (Site → E)) (b c : Site → E) : Submodule ℂ (ℂ × ℂ) :=
  (LinearMap.range ((germ E).comp a)).comap
    ((LinearMap.fst ℂ ℂ ℂ).smulRight (germ E b) +
      (LinearMap.snd ℂ ℂ ℂ).smulRight (germ E c))

theorem mem_allowed [FiniteDimensional ℂ V] (a : V →ₗ[ℂ] (Site → E))
    (b c : Site → E) (u : ℂ × ℂ) :
    u ∈ allowed a b c ↔ ∀ ε : ℝ, 0 < ε → closeAt a (u.1 • b + u.2 • c) ε := by
  change u.1 • germ E b + u.2 • germ E c ∈ LinearMap.range ((germ E).comp a) ↔ _
  rw [← map_smul, ← map_smul, ← map_add]
  constructor
  · rintro ⟨v, hv⟩ ε hε
    have h : germ E (u.1 • b + u.2 • c) = germ E (a v) := hv.symm
    refine ⟨v, ?_⟩
    simpa only [Pi.sub_apply, dist_zero_right] using
      Metric.tendsto_nhds.mp (germ_eq.mp h) ε hε
  · intro h
    obtain ⟨v, hv⟩ := block_closure a _ h
    exact ⟨v, (germ_eq.mpr hv).symm⟩

/-- In a plane, if every two subspaces have a nonzero common vector,
then the whole family has a nonzero common vector. -/
theorem common_direction {I : Type*} (U : I → Submodule ℂ (ℂ × ℂ))
    (h : ∀ i j, ∃ u : ℂ × ℂ, u ≠ 0 ∧ u ∈ U i ∧ u ∈ U j) :
    ∃ u : ℂ × ℂ, u ≠ 0 ∧ ∀ i, u ∈ U i := by
  by_cases all : ∀ i, U i = ⊤
  · exact ⟨(1, 0), by simp, fun i => by rw [all i]; trivial⟩
  push_neg at all
  obtain ⟨i, hi⟩ := all
  obtain ⟨x, hx, hxi, _⟩ := h i i
  refine ⟨x, hx, fun j => ?_⟩
  obtain ⟨y, hy, hyi, hyj⟩ := h i j
  by_contra bad
  have h₁ : (⊥ : Submodule ℂ (ℂ × ℂ)) < U i ⊓ U j :=
    lt_iff_le_not_le.mpr ⟨bot_le, fun le => hy (le ⟨hyi, hyj⟩)⟩
  have h₂ : U i ⊓ U j < U i :=
    lt_iff_le_not_le.mpr ⟨inf_le_left, fun le => bad (le hxi).2⟩
  have h₃ : finrank ℂ (U i) < 2 := by
    simpa [finrank_prod] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hi)
  have h₄ := Submodule.finrank_lt_finrank_of_lt h₁
  have h₅ := Submodule.finrank_lt_finrank_of_lt h₂
  omega

end Algebra

variable {P : Programme} (R' : Renormalization P.tr) {G : ℕ → Set Label}

/-- At a single tolerance, allow a different chart for each pair. -/
def attempt (q r : Question R' G) (J K : Currents) (ε : ℝ) : Prop :=
  ∃ z : ℂ, closeAt (design R' q) (response R' q J + z • response R' q K) ε ∧
    closeAt (design R' r) (response R' r J + z • response R' r K) ε

def directions (q : Question R' G) (J K : Currents) : Submodule ℂ (ℂ × ℂ) :=
  allowed (design R' q) (response R' q J) (response R' q K)

theorem attempt_mono (q r : Question R' G) (J K : Currents) {ε η : ℝ}
    (h : attempt R' q r J K ε) (hle : ε ≤ η) : attempt R' q r J K η := by
  obtain ⟨z, hz, hw⟩ := h
  exact ⟨z, relax _ _ hz hle, relax _ _ hw hle⟩

theorem attempt_direction (q r : Question R' G) (J K : Currents)
    (h : ∀ ε : ℝ, 0 < ε → attempt R' q r J K ε) :
    ∃ z : ℂ, (1, z) ∈ directions R' q J K ∧ (1, z) ∈ directions R' r J K := by
  obtain ⟨z, hz, hw⟩ := freeze_pair (design R' q) (response R' q J) (response R' q K)
    (design R' r) (response R' r J) (response R' r K) h
  refine ⟨z, ?_, ?_⟩
  · simpa only [directions, mem_allowed, one_smul] using hz
  · simpa only [directions, mem_allowed, one_smul] using hw

theorem swap_direction (q : Question R' G) (J K : Currents) (z : ℂ)
    (h : (1, z) ∈ directions R' q K J) : (z, 1) ∈ directions R' q J K := by
  rw [directions, mem_allowed] at h ⊢
  simpa only [one_smul, add_comm] using h

theorem pair_direction (q r : Question R' G) (J K : Currents)
    (h : ∀ ε : ℝ, 0 < ε → attempt R' q r J K ε ∨ attempt R' q r K J ε) :
    ∃ u : ℂ × ℂ, u ≠ 0 ∧ u ∈ directions R' q J K ∧ u ∈ directions R' r J K := by
  by_cases hf : ∀ ε : ℝ, 0 < ε → attempt R' q r J K ε
  · obtain ⟨z, hz, hw⟩ := attempt_direction R' q r J K hf
    exact ⟨(1, z), by simp, hz, hw⟩
  push_neg at hf
  obtain ⟨η, hη, bad⟩ := hf
  have hs : ∀ ε : ℝ, 0 < ε → attempt R' q r K J ε := by
    intro ε hε
    rcases h (min ε η) (lt_min hε hη) with ha | hb
    · exact (bad (attempt_mono R' q r J K ha (min_le_right _ _))).elim
    · exact attempt_mono R' q r K J hb (min_le_left _ _)
  obtain ⟨z, hz, hw⟩ := attempt_direction R' q r K J hs
  exact ⟨(z, 1), by simp, swap_direction R' q J K z hz, swap_direction R' r J K z hw⟩

/-- Use the actual two rows of originalSTReading, before transport. -/
def errorAt (q : Question R' G) (u : ℂ × ℂ) (ε : ℝ) : Prop :=
  closeAt (design R' q) (response R' q (fromReading ![u.1, u.2])) ε

/-- The pair can change with both questions and the tolerance. Scaling
both coefficients towards zero does not make the test easier. -/
def Relative (G : ℕ → Set Label) : Prop :=
  ∀ q r : Question R' G, ∀ ε : ℝ, 0 < ε → ∃ u : ℂ × ℂ, u ≠ 0 ∧
    errorAt R' q u (‖u‖ * ε) ∧ errorAt R' r u (‖u‖ * ε)

theorem response_scale (q : Question R' G) (J : Currents) (z : ℂ) :
    response R' q (z • J) = z • response R' q J := by
  funext t p
  let v := p.val
  have e := shell_scale R' v.s (fun μ => J μ q.α) z v.g
  exact Prod.ext (congrFun (e (reference v.g) [] q.V) t) (congrFun (e v.F v.l q.V) t)

theorem errorAt_iff (q : Question R' G) (u : ℂ × ℂ) (ε : ℝ) :
    errorAt R' q u ε ↔ closeAt (design R' q)
      (u.1 • response R' q sColumn + u.2 • response R' q tColumn) ε := by
  rw [errorAt, fromReading_eq]
  change closeAt (design R' q) (response R' q (LatticeSymm.current u.1 u.2)) ε ↔ _
  rw [column_formula, response_affine, response_scale]

theorem relative_pair (h : Relative R' G) (q r : Question R' G) :
    ∃ u : ℂ × ℂ, u ≠ 0 ∧
      u ∈ directions R' q sColumn tColumn ∧ u ∈ directions R' r sColumn tColumn := by
  apply pair_direction
  intro ε hε
  obtain ⟨u, hu, hq, hr⟩ := h q r ε hε
  rw [errorAt_iff] at hq hr
  have nz := norm_pos_iff.mpr hu
  rcases le_total ‖u.2‖ ‖u.1‖ with hle | hle
  · have e : ‖u‖ = ‖u.1‖ := (Prod.norm_def u).trans (max_eq_left hle)
    rw [e] at nz hq hr
    have hs := norm_pos_iff.mp nz
    exact Or.inl ⟨u.1⁻¹ * u.2, divide_fit _ _ _ _ _ hs hq, divide_fit _ _ _ _ _ hs hr⟩
  · have e : ‖u‖ = ‖u.2‖ := (Prod.norm_def u).trans (max_eq_right hle)
    rw [e] at nz hq hr
    rw [add_comm (u.1 • response R' q sColumn)] at hq
    rw [add_comm (u.1 • response R' r sColumn)] at hr
    have ht := norm_pos_iff.mp nz
    exact Or.inr ⟨u.2⁻¹ * u.1, divide_fit _ _ _ _ _ ht hq, divide_fit _ _ _ _ _ ht hr⟩

theorem fixed_direction_iff (G : ℕ → Set Label)
    (span : ∀ k, Submodule.span ℂ (G k) = Label.dim k) (n : Names) (u : ℂ × ℂ) :
    (∀ q : Question R' G, u ∈ directions R' q sColumn tColumn) ↔
      Realizes R' (LatticeSymm.names u.1 u.2 n) := by
  have test (q : Question R' G) :
      u ∈ directions R' q sColumn tColumn ↔ TestOn (observations R')
        (current R' (fun μ => LatticeSymm.current u.1 u.2 μ q.α))
        (Label.dim (q.k + 1)) q.V q.S := by
    rw [directions, mem_allowed, testOn_iff_norm]
    simp_rw [← errorAt_iff R' q u]
    simp only [errorAt, fromReading_eq]
    rfl
  rw [Realizes, ← ward_iff R' _ G span]
  constructor
  · intro h α k V hV S hs
    let q : Question R' G := ⟨α, k, V, hV, S, hs⟩
    exact (test q).mp (h q)
  · intro h q
    exact (test q).mpr (h q.α q.k q.V q.input q.S q.small)

/-- There is no choice of a preferred nonzero coefficient in this test.
The common current is obtained before either tail index is chosen. -/
theorem relative_iff (G : ℕ → Set Label)
    (span : ∀ k, Submodule.span ℂ (G k) = Label.dim k) (n : Names) :
    Relative R' G ↔
      ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ Realizes R' (LatticeSymm.names s t n) := by
  constructor
  · intro h
    obtain ⟨u, hu, ha⟩ := common_direction (fun q : Question R' G =>
      directions R' q sColumn tColumn) (relative_pair R' h)
    refine ⟨u.1, u.2, ?_, (fixed_direction_iff R' G span n u).mp ha⟩
    by_contra bad
    push_neg at bad
    exact hu (Prod.ext bad.1 bad.2)
  · rintro ⟨s, t, hn, hw⟩ q r ε hε
    let u : ℂ × ℂ := (s, t)
    have hu : u ≠ 0 := by
      intro e
      rcases hn with hs | ht
      · exact hs (congrArg Prod.fst e)
      · exact ht (congrArg Prod.snd e)
    have ha := (fixed_direction_iff R' G span n u).mpr hw
    have he (p : Question R' G) : errorAt R' p u (‖u‖ * ε) := by
      rw [errorAt_iff]
      exact (mem_allowed _ _ _ u).mp (ha p) _ (mul_pos (norm_pos_iff.mpr hu) hε)
    exact ⟨u, hu, he q, he r⟩

end WardInterpolation.Native
end
