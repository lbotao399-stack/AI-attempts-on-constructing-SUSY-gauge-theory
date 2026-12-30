import LatticeDag.Root

/-!
# Joint check of the leaves of `final_of_leaves`

Small facts about all leaves at once. Nothing here is used by `Root.lean`.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap Module LatticeDag LatticeDag.FieldNodes

namespace Joint

/-! ## `Chosen` does not see the charges -/

/-- The same theory with all charges, currents and constants equal to zero. -/
@[reducible] def blank (T : Theory) : Theory :=
  { T with δ := 0, δb := 0, Q := 0, Qb := 0, a := 0, r := 0, rb := 0, φ := 0, φb := 0, R := 0, J := 0, Jb := 0, Θ := 0 }

def blankM (M : Mixture) : Mixture := ⟨blank M.T, M.read, M.W⟩

theorem built_blank {S G o M} (h : Built S G o M) : Built S G o (blankM M) where
  euclidean := h.euclidean
  value := h.value
  continues := h.continues
  onto := h.onto
  dim := h.dim
  ker := h.ker
  star := h.star
  rot := h.rot
  der := h.der
  spaces := ⟨h.spaces.dim_mono, h.spaces.dim_finite, h.spaces.dim_top, h.spaces.der_dim, h.spaces.star_dim⟩
  rotations := ⟨h.rotations.rot_dim, h.rotations.rot_poly⟩
  fields := { h.fields with }
  relativity := { h.relativity with }
  locality := { h.locality with }

theorem energyZero_blank (T : Theory) : EnergyZero (blank T) := by
  intro α' μ α g f ρ τ r _ _ _
  change ⟪(T.Ω : T.H), ((T.field 0 f * T.field 0 g + T.field 0 g * T.field 0 f) T.Ω : T.H)⟫_ℂ = 0
  simp

/-- The programme with the blank choice. Trajectory, renormalization, selections and `E` are the same. -/
@[reducible] def blankP (P : Programme) : Programme := ⟨P.tr, P.R, fun s => blankM (P.limit s)⟩

/-- **The choice of the charges is invisible in the leaves about fields.** From any choice with `Chosen` one gets another one with `Chosen` for which
`VacuumEnergyZero` holds for free and `ChargeScale` is false. So `Chosen` and `ChargeLeaves` can hold together only for a choice that
names the charges, and no hypothesis of `final_of_leaves` says which. -/
theorem blank_choice (P : Programme) (E : Euclid P) (h : Chosen P E) (s : Selection P.R) :
    Chosen (blankP P) ⟨E.o, E.G⟩ ∧ (blankP P).VacuumEnergyZero ∧ ¬ Charges.ChargeScale (blankP P) := by
  refine ⟨fun s hs => ?_, fun s => energyZero_blank _, fun c => ?_⟩
  · by_cases e : ∃ M, Built s.S (E.G s) (E.o s) M
    · exact built_blank (h s e)
    · exact absurd hs e
  · exact lt_irrefl (0 : ℝ) (c s (energyZero_blank _)).a_pos

/-- But every label of the limit theory has a name on the lattice. So the charges can be named inside `Label`. -/
theorem names {P : Programme} {E : Euclid P} (h : Chosen P E) (s : Selection P.R) (b : ∃ M, Built s.S (E.G s) (E.o s) M) :
    (∃ V, (P.limit s).read V = (P.limit s).T.φ) ∧ (∀ μ α, ∃ V, (P.limit s).read V = (P.limit s).T.J μ α) ∧
      ∀ μ ν, ∃ V, (P.limit s).read V = (P.limit s).T.Θ μ ν :=
  ⟨(h s b).onto _, fun _ _ => (h s b).onto _, fun _ _ => (h s b).onto _⟩

/-! ## One limit for all selections -/

/-- If the correlation functions already converge along `P.tr`, every selection has the same limit on time-ordered tests. So a choice of `P.R` that
depends on the limit is possible after the trajectory is thinned. -/
theorem selection_agree {tr : Trajectory} {R : Renormalization tr} {S₀ : Schwinger} (h : LimitIs R S₀) (s : Selection R)
    {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (hf : TimeOrdered f) : s.S k V f = S₀ k V f := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', hb'⟩ := s.limit
  obtain ⟨h1, h2⟩ := hb k V f hf
  obtain ⟨h3, h4⟩ := hb' k V f hf
  refine tendsto_nhds_unique h4 ((h2.comp s.hp.tendsto_atTop).congr' ?_)
  filter_upwards [s.hp.tendsto_atTop.eventually h1, h3] with i h5 h6
  exact tendsto_nhds_unique (h5.comp s.hc.tendsto_atTop) h6

/-! ## One trajectory: `Grid`, the sides and `Auxiliary.lattice_side` at once -/

/-- The numbers of the notes: spacings `a N = 1 / (32 · 3^j · L^N)`, first lattice `a₀ = a s`, periods `3 ^ p i` along any
subsequence `p`, and the side `d = 3^e` of P with `-j ≤ e`. They give the clauses `sites` and `cells` of `Grid`, an even number of
sites on each side of A and of P for **all** `N`, and `d` smaller than all late periods. -/
theorem numbers (L j s : ℕ) (hL : 0 < L) (p : ℕ → ℕ) (hp : StrictMono p) (e : ℤ) (he : -(j : ℤ) ≤ e) :
    let a : ℕ → ℝ := fun N => 1 / (32 * 3 ^ j * L ^ N)
    (∀ N ≥ s, ∃ q : ℕ, a s = q * a N) ∧
    (∀ x : ℝ, ∃ m : ℕ, x < m * a s ∧ ∀ᶠ i in atTop, ∃ H : ℕ, (3 : ℝ) ^ p i = 2 * H * (2 * m * a s)) ∧
    (∀ i N, ∃ n : ℕ, Even n ∧ 2 ≤ n ∧ (n : ℝ) * a N = 3 ^ p i) ∧
    (∀ N, ∃ n : ℕ, Even n ∧ 2 ≤ n ∧ (n : ℝ) * a N = (3 : ℝ) ^ e) ∧
    ∀ᶠ i in atTop, (3 : ℝ) ^ e < 3 ^ p i := by
  have L0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have ev (k N : ℕ) : Even (32 * 3 ^ k * L ^ N) ∧ 2 ≤ 32 * 3 ^ k * L ^ N := by
    refine ⟨⟨16 * 3 ^ k * L ^ N, by ring⟩, ?_⟩
    have : 0 < 3 ^ k * L ^ N := by positivity
    nlinarith
  intro a
  refine ⟨fun N hN => ⟨L ^ (N - s), ?_⟩, fun x => ?_, fun i N => ⟨32 * 3 ^ (j + p i) * L ^ N, (ev _ _).1, (ev _ _).2, ?_⟩, fun N => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    simp only [a, Nat.add_sub_cancel_left]
    push_cast; field_simp; ring
  · obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (4 * 3 ^ j * x) (show (1 : ℝ) < 3 by norm_num)
    refine ⟨8 * 3 ^ t * L ^ s, ?_, ?_⟩
    · simp only [a]; push_cast
      rw [show (8 * 3 ^ t * (L : ℝ) ^ s) * (1 / (32 * 3 ^ j * L ^ s)) = 3 ^ t / (4 * 3 ^ j) by field_simp; ring, lt_div_iff₀ (by positivity)]
      linarith
    · filter_upwards [hp.tendsto_atTop.eventually_ge_atTop t] with i hi
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hi
      refine ⟨3 ^ (u + j), ?_⟩
      simp only [a, hu]; push_cast; field_simp; ring
  · simp only [a]; push_cast; field_simp; ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = j + e := ⟨(j + e).toNat, by omega⟩
    refine ⟨32 * 3 ^ k * L ^ N, (ev _ _).1, (ev _ _).2, ?_⟩
    have : (3 : ℝ) ^ k = 3 ^ j * 3 ^ e := by
      rw [← zpow_natCast, hk, zpow_add₀ (by norm_num), zpow_natCast]
    simp only [a]; push_cast; rw [this]; field_simp; ring
  · have : Tendsto (fun i => (3 : ℝ) ^ p i) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hp.tendsto_atTop
    exact this.eventually_gt_atTop _

/-! ## One renormalization for all dimensions -/

/-- One step: a map with `f (A) = B` can be changed outside `A` such that it takes `A'` onto `B'`. -/
theorem step_map {L Q : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup Q] [Module ℂ Q] {A A' : Submodule ℂ L} {B B' : Submodule ℂ Q}
    (hA : A ≤ A') (hB : B ≤ B') [FiniteDimensional ℂ A'] [FiniteDimensional ℂ B'] (f : L →ₗ[ℂ] Q) (hf : A.map f = B)
    (hr : finrank ℂ B' + finrank ℂ A ≤ finrank ℂ A' + finrank ℂ B) :
    ∃ g : L →ₗ[ℂ] Q, (∀ x ∈ A, g x = f x) ∧ A'.map g = B' := by
  haveI : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le hA
  haveI : FiniteDimensional ℂ B := Submodule.finiteDimensional_of_le hB
  obtain ⟨C₀, hC₀⟩ := A.exists_isCompl
  obtain ⟨D₀, hD₀⟩ := B.exists_isCompl
  set C := C₀ ⊓ A' with hC
  set D := D₀ ⊓ B' with hD
  haveI : FiniteDimensional ℂ C := Submodule.finiteDimensional_of_le inf_le_right
  haveI : FiniteDimensional ℂ D := Submodule.finiteDimensional_of_le inf_le_right
  have sA : A ⊔ C = A' := by rw [hC, ← sup_inf_assoc_of_le C₀ hA, hC₀.sup_eq_top, top_inf_eq]
  have sB : B ⊔ D = B' := by rw [hD, ← sup_inf_assoc_of_le D₀ hB, hD₀.sup_eq_top, top_inf_eq]
  have dA : A ⊓ C = ⊥ := le_bot_iff.1 ((inf_le_inf_left _ inf_le_left).trans hC₀.inf_eq_bot.le)
  have dB : B ⊓ D = ⊥ := le_bot_iff.1 ((inf_le_inf_left _ inf_le_left).trans hD₀.inf_eq_bot.le)
  have nA := Submodule.finrank_sup_add_finrank_inf_eq A C
  have nB := Submodule.finrank_sup_add_finrank_inf_eq B D
  rw [sA, dA, finrank_bot] at nA
  rw [sB, dB, finrank_bot] at nB
  have le : finrank ℂ D ≤ finrank ℂ C := by omega
  -- a map of `C` onto `D`
  obtain ⟨φ, hφ⟩ : ∃ φ : C →ₗ[ℂ] D, LinearMap.range φ = ⊤ := by
    let b := finBasis ℂ C
    let d := finBasis ℂ D
    refine ⟨b.constr ℂ fun i => if h : i.1 < finrank ℂ D then d ⟨i, h⟩ else 0, ?_⟩
    rw [eq_top_iff, ← d.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨b ⟨i, i.2.trans_le le⟩, ?_⟩
    rw [Basis.constr_basis, dif_pos i.2]
  obtain ⟨u, hu⟩ := LinearMap.exists_extend (D.subtype ∘ₗ φ - f ∘ₗ C.subtype)
  let w := u ∘ₗ C₀.subtype ∘ₗ Submodule.linearProjOfIsCompl C₀ A hC₀.symm
  have wA (x) (hx : x ∈ A) : w x = 0 := by
    simp only [w, LinearMap.comp_apply]
    rw [(Submodule.linearProjOfIsCompl_apply_eq_zero_iff hC₀.symm).2 hx, map_zero, map_zero]
  have wC (x : C) : w x = φ x - f x := by
    have h : Submodule.linearProjOfIsCompl C₀ A hC₀.symm x = ⟨x, x.2.1⟩ := Submodule.linearProjOfIsCompl_apply_left hC₀.symm ⟨x, x.2.1⟩
    simp only [w, LinearMap.comp_apply]
    rw [h]
    exact LinearMap.congr_fun hu x
  refine ⟨f + w, fun x hx => by rw [LinearMap.add_apply, wA x hx, add_zero], ?_⟩
  have m1 : A.map (f + w) = B := by
    rw [← hf]
    ext y
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by simp [wA x hx]⟩
  have m2 : C.map (f + w) = D := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [LinearMap.add_apply, wC ⟨x, hx⟩, add_sub_cancel]
      exact (φ ⟨x, hx⟩).2
    · intro hy
      obtain ⟨x, hx⟩ : (⟨y, hy⟩ : D) ∈ LinearMap.range φ := hφ ▸ Submodule.mem_top
      exact ⟨x, x.2, by rw [LinearMap.add_apply, wC x, add_sub_cancel, hx]⟩
  rw [← sA, Submodule.map_sup, m1, m2, sB]

/-- **One map for all dimensions.** `A n` are the labels up to dimension `n`, `B n` the independent fields of the limit up to dimension `n`. If each
step of `A` has at least as many new vectors as the step of `B`, one linear map takes each `A n` onto `B n`. With `A n = Label.dim n` and
`B n = 𝒱_n / 𝒩` of Field equations this is the choice of one `P.R` for `Derivatives`, `FieldEquations` and `FreeLimit`: the image of
`A n` is everything up to dimension `n`, for all `n` at once. -/
theorem one_map {L Q : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup Q] [Module ℂ Q] (A : ℕ → Submodule ℂ L) (B : ℕ → Submodule ℂ Q)
    (hA : Monotone A) (hB : Monotone B) (top : ∀ x, ∃ n, x ∈ A n) (fA : ∀ n, FiniteDimensional ℂ (A n)) (fB : ∀ n, FiniteDimensional ℂ (B n))
    (h0 : finrank ℂ (B 0) ≤ finrank ℂ (A 0))
    (step : ∀ n, finrank ℂ (B (n + 1)) + finrank ℂ (A n) ≤ finrank ℂ (A (n + 1)) + finrank ℂ (B n)) :
    ∃ ρ : L →ₗ[ℂ] Q, ∀ n, (A n).map ρ = B n := by
  classical
  obtain ⟨f₀, -, h₀⟩ := step_map (bot_le : ⊥ ≤ A 0) (bot_le : ⊥ ≤ B 0) 0 (by simp) (by simpa using h0)
  have ex (n : ℕ) (f : {f : L →ₗ[ℂ] Q // (A n).map f = B n}) :
      ∃ g : {g : L →ₗ[ℂ] Q // (A (n + 1)).map g = B (n + 1)}, ∀ x ∈ A n, g.1 x = f.1 x := by
    obtain ⟨g, h1, h2⟩ := step_map (hA n.le_succ) (hB n.le_succ) f.1 f.2 (step n)
    exact ⟨⟨g, h2⟩, h1⟩
  choose next hnext using ex
  let F : ∀ n, {f : L →ₗ[ℂ] Q // (A n).map f = B n} := fun n => Nat.rec ⟨f₀, h₀⟩ next n
  have stable (n m : ℕ) (h : n ≤ m) (x : L) (hx : x ∈ A n) : (F m).1 x = (F n).1 x := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (hnext m (F m) x (hA h hx)).trans ih
  let v : L → Q := fun x => (F (Nat.find (top x))).1 x
  have hv (n : ℕ) (x : L) (hx : x ∈ A n) : v x = (F n).1 x := (stable _ n (Nat.find_min' (top x) hx) x (Nat.find_spec (top x))).symm
  let ρ : L →ₗ[ℂ] Q :=
    { toFun := v
      map_add' := fun x y => by
        obtain ⟨n, hn⟩ := top x
        obtain ⟨m, hm⟩ := top y
        have h1 := hA (le_max_left n m) hn
        have h2 := hA (le_max_right n m) hm
        rw [hv _ _ h1, hv _ _ h2, hv _ _ (add_mem h1 h2), map_add]
      map_smul' := fun c x => by
        obtain ⟨n, hn⟩ := top x
        rw [hv _ _ hn, hv _ _ (Submodule.smul_mem _ c hn), map_smul, RingHom.id_apply] }
  refine ⟨ρ, fun n => ?_⟩
  rw [← (F n).2]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hv n x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hv n x hx⟩

end Joint
