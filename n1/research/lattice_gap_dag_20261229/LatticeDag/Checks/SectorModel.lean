import LatticeDag.SectorNodes
import GoT.Lib.Lorentz
import GoT.Lib.Shrink

/-! A small model for the leaves of `SectorNodes.lean`: two sectors, energy zero. It tests quantifiers and null sets, no analysis. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap

namespace LatticeDag.Sectors.Model

/-! ## A nonzero theory with two sectors

The only field is a number in each sector: `φ_V(h) = V c ∫ h` with `c = 1` in one sector and `c = -1` in the other.
All clauses that the leaves assume hold for it. -/

/-! ### Integrals of test functions -/

theorem det_lorentz (A : SL2) : |LinearMap.det (lorentz A)| = 1 := by
  let b : Basis (Fin 4) ℝ E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M := LinearMap.toMatrix b b (lorentz A)
  let e : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i => if i = 0 then 1 else -1
  have hM (i j) : M i j = lorentz A (EuclideanSpace.single j 1) i := by
    simp [M, b, LinearMap.toMatrix_apply]
  have q (i j) : M 0 i * M 0 j - M 1 i * M 1 j - M 2 i * M 2 j - M 3 i * M 3 j = e i j := by
    have := Lorentz.mdot_lorentz A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [Lorentz.mdot, Fin.sum_univ_three] at this
    simp only [hM]
    refine Eq.trans ?_ (this.trans ?_)
    · change _ = _ - (_ + _ + _)
      rw [sub_sub, sub_sub, ← add_assoc]
      rfl
    · simp only [EuclideanSpace.single_apply, e, Matrix.diagonal_apply]
      fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff]
  have k : M.transpose * e * M = e := by
    ext i j
    rw [← q i j, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [e, Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [if_pos trivial, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    ring
  have d := congrArg Matrix.det k
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at d
  have de : e.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_four, if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    norm_num
  have : M.det * M.det = 1 := by
    have : e.det * (M.det * M.det - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    exacts [absurd h de, by linarith]
  rw [← LinearMap.det_toMatrix b]
  rcases mul_self_eq_one_iff.mp this with h | h <;> simp [M] at h <;> simp [h]

theorem int_lor (A : SL2) (h h' : Test) (e : ∀ x, h' (lorentz A x) = h x) : ∫ x, h' x = ∫ x, h x := by
  have d : LinearMap.det (lorentz A) ≠ 0 := fun h => by have := det_lorentz A; rw [h] at this; simp at this
  have m := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E4) d
  rw [abs_inv, det_lorentz, inv_one, ENNReal.ofReal_one, one_smul] at m
  have c : Continuous (lorentz A) := LinearMap.continuous_of_finiteDimensional _
  conv_lhs => rw [← m]
  rw [integral_map c.aemeasurable h'.continuous.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall e)

theorem int_der (μ : Fin 4) (h h' : Test) (e : ∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) :
    ∫ x, h' x = 0 :=
  integral_der h h' _ e

def int : Test →ₗ[ℂ] ℂ := (SchwartzMap.integralCLM ℂ (volume : Measure E4)).toLinearMap

theorem int_apply (h : Test) : int h = ∫ x, h x := rfl

theorem int_le : ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ h, ‖int h‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h := by
  obtain ⟨s, C, -, b⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ)
    ((normSeminorm ℂ ℂ).comp int) (by
      have : Continuous int := (SchwartzMap.integralCLM ℂ (volume : Measure E4)).continuous
      exact continuous_norm.comp this)
  exact ⟨C, s, C.2, fun h => b h⟩

/-! ### The theory of a number -/

section
variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trivial representation. -/
def triv : PoincareRep H where
  trans _ := LinearIsometryEquiv.refl ℂ H
  trans_add _ _ _ := rfl
  trans_continuous _ := continuous_const
  lor := 1
  lor_continuous _ := continuous_const
  covariant _ _ _ := rfl

variable {H}

omit [CompleteSpace H] in
theorem triv_mem (v : H) : v ∈ (triv H).smooth := by
  change ContDiff ℝ ∞ fun _ : E4 => v
  exact contDiff_const

omit [CompleteSpace H] in
theorem triv_gen (e : E4) : (triv H).gen e = 0 := by
  ext v
  change fderiv ℝ (fun _ : E4 => (v : H)) 0 e = 0
  simp

omit [CompleteSpace H] in
theorem triv_P (μ) : (triv H).P μ = 0 := by rw [PoincareRep.P, triv_gen, smul_zero]

omit [CompleteSpace H] in
theorem triv_energy (k) : (triv H).energy k = 1 := by rw [PoincareRep.energy, triv_P, add_zero, one_pow]

/-- An operator on the smooth vectors, which are all vectors. -/
def lift (m : H →L[ℂ] H) : Module.End ℂ (triv H).smooth where
  toFun v := ⟨m v, triv_mem _⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def fld (m : H →L[ℂ] H) : ℂ →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ (triv H).smooth :=
  LinearMap.mk₂ ℂ (fun V h => (V * int h) • lift m) (fun a b c => by dsimp only; rw [add_mul, add_smul])
    (fun a b c => by dsimp only; rw [smul_eq_mul, mul_assoc, mul_smul])
    (fun a b c => by dsimp only; rw [map_add, mul_add, add_smul])
    (fun c V h => by dsimp only; rw [map_smul, smul_eq_mul, mul_left_comm, mul_smul])

/-- The field of the label `V` is the operator `V (∫ h) m`. -/
@[reducible] def theory (m : H →L[ℂ] H) (Ω : H) : Theory where
  H := H
  U := triv H
  Ω := ⟨Ω, triv_mem _⟩
  L := ℂ
  dim _ := ⊤
  field := fld m
  der _ := 0
  star := { toFun := conj, map_add' := map_add _, map_smul' := map_mul _ }
  rot := 1
  δ _ := 0
  δb _ := 0
  Q _ := 0
  Qb _ := 0
  a := 1
  r := 0
  rb := 0
  φ := 0
  φb := 0
  R _ := 0
  J _ _ := 0
  Jb _ _ := 0
  Θ _ _ := 0

variable (m : H →L[ℂ] H) (Ω : H)

theorem field_apply (V : ℂ) (h : Test) (v : (triv H).smooth) :
    (((theory m Ω).field V h v : (triv H).smooth) : H) = (V * ∫ x, h x) • m v := rfl

theorem spaces : LabelSpaces (theory m Ω) where
  dim_mono _ _ _ := le_rfl
  dim_finite _ := inferInstanceAs (FiniteDimensional ℂ (⊤ : Submodule ℂ ℂ))
  dim_top _ := ⟨0, trivial⟩
  der_dim _ _ _ _ := trivial
  star_dim _ _ _ := trivial

theorem rotations : LabelRotations (theory m Ω) where
  rot_dim _ _ _ _ := trivial
  rot_poly V ℓ := ⟨MvPolynomial.C (ℓ V), fun A B => by
    rw [MvPolynomial.eval_C]; rfl⟩

theorem labelCharges : LabelCharges (theory m Ω) := ⟨one_pos, fun _ _ _ _ => ⟨trivial, trivial⟩⟩

theorem local_all (cy : ∀ v, v ∈ Submodule.span ℂ {Ω, m Ω}) (v : (triv H).smooth) : v ∈ (theory m Ω).localVectors := by
  obtain ⟨e, he⟩ := exists_shrinks 0
  have ce : HasCompactSupport (e 0) := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((subset_tsupport _).trans (he 0).2.2)
  have m0 : (⟨Ω, triv_mem _⟩ : (triv H).smooth) ∈ (theory m Ω).localVectors := Submodule.subset_span ⟨[], by simp, rfl⟩
  have m1 : (⟨m Ω, triv_mem _⟩ : (triv H).smooth) ∈ (theory m Ω).localVectors := by
    refine Submodule.subset_span ⟨[((1 : ℂ), e 0)], by simpa using ce, Subtype.ext ?_⟩
    change m Ω = ((1 : ℂ) * ∫ x, e 0 x) • m Ω
    rw [(he 0).2.1, one_mul, one_smul]
  obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.mp (cy v)
  have : v = a • ⟨Ω, triv_mem _⟩ + b • ⟨m Ω, triv_mem _⟩ := Subtype.ext h.symm
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ m0) (Submodule.smul_mem _ _ m1)

theorem operators (hm : ∀ v w, ⟪w, m v⟫_ℂ = ⟪m w, v⟫_ℂ) (h1 : ‖Ω‖ = 1) (cy : ∀ v, v ∈ Submodule.span ℂ {Ω, m Ω}) :
    Operators (theory m Ω) where
  fields :=
    { vacuum_norm := h1
      vacuum_trans := fun _ => rfl
      field_bound := fun V => by
        obtain ⟨C, s, C0, b⟩ := int_le
        refine ⟨0, fun k => ⟨‖V‖ * C * ‖m‖, s, fun h v => ?_⟩⟩
        change ‖(((triv H).energy k _ : (triv H).smooth) : H)‖ ≤ _ * ‖(((triv H).energy (k + 0) v : (triv H).smooth) : H)‖
        rw [triv_energy, triv_energy, Module.End.one_apply, Module.End.one_apply, field_apply, norm_smul, norm_mul]
        calc ‖V‖ * ‖∫ x, h x‖ * ‖m v‖ ≤ ‖V‖ * (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h) * (‖m‖ * ‖(v : H)‖) := by
              gcongr
              exacts [b h, m.le_opNorm _]
          _ = _ := by ring
      field_star := fun V h h' e v w => by
        have : ∫ x, h' x = conj (∫ x, h x) := by simp only [e, integral_conj]
        change ⟪(w : H), (V * ∫ x, h x) • m v⟫_ℂ = ⟪(conj V * ∫ x, h' x) • m w, (v : H)⟫_ℂ
        rw [this, inner_smul_left, inner_smul_right, map_mul, conj_conj, conj_conj, hm]
      field_der := fun V μ h h' e => by
        ext v
        change ((0 : ℂ) * _) • m v = _
        rw [LinearMap.smul_apply, Submodule.coe_smul]
        change _ = _ • ((V * ∫ x, h' x) • m v)
        rw [int_der μ h h' e, zero_mul, mul_zero, zero_smul, smul_zero]
      field_trans := fun V y h h' e v => by
        change (V * ∫ x, h x) • m v = (V * ∫ x, h' x) • m v
        rw [← integral_add_right_eq_self (fun x => h' x) y]
        simp only [e]
      cyclic := fun v k s s0 => by
        refine ⟨v, local_all m Ω cy v, ?_⟩
        rwa [sub_self, map_zero, Submodule.coe_zero, norm_zero] }
  locality :=
    { local_even := fun V W _ f g _ => by
        change ((V * int f) • lift m) * ((W * int g) • lift m) = ((W * int g) • lift m) * ((V * int f) • lift m)
        simp only [smul_mul_assoc, mul_smul_comm]
        rw [smul_comm]
      local_odd := fun V W h _ f g _ => by
        have : V = 0 := by
          have h : V = -V := h
          linear_combination h / 2
        subst this; simp }
  relativity :=
    { spectrum := fun f d v => by
        have z : (0 : E4) ∉ tsupport (PoincareRep.symbol f) := fun h => Set.disjoint_left.mp d h (by simp [forwardCone, spaceSq])
        have := image_eq_zero_of_nmem_tsupport z
        change ∫ x, f x • v = 0
        rw [integral_smul_const]
        simp [PoincareRep.symbol] at this
        rw [this, zero_smul]
      vacuum_lor := fun _ => rfl
      field_lor := fun V A A' h h' _ e v => by
        change (V * ∫ x, h x) • m v = (V * ∫ x, h' x) • m v
        rw [int_lor A h h' e] }
  charges :=
    { charge_star := fun _ v w => by simp
      charge_vacuum := fun _ => ⟨rfl, rfl⟩
      charge_anti := fun _ _ => by simp
      charge_mixed := fun α β => by
        change _ = _ • ∑ μ, pauli μ α β • (triv H).P μ
        simp [triv_P]
      charge_lor := fun _ _ _ => by simp
      variation := fun _ _ _ => by simp }
  stress := fun ν V h f ρ τ r _ _ _ => by
    change _ = (triv H).P ν * _ - _ * (triv H).P ν
    rw [triv_P, zero_mul, mul_zero, sub_zero]
    have : (theory m Ω).momentumDensity ν = 0 := by rw [Theory.momentumDensity]; exact smul_zero _
    rw [this, map_zero, LinearMap.zero_apply, zero_mul, mul_zero, sub_zero]

end

/-! ### Two sectors -/

abbrev H2 := EuclideanSpace ℂ (Fin 2)

def sign (i : Fin 2) : ℂ := if i = 0 then 1 else -1

def mix : H2 →L[ℂ] H2 := LinearMap.toContinuousLinearMap
  { toFun := fun v => (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun i => sign i * v i
    map_add' := fun v w => by ext i; simp [mul_add]
    map_smul' := fun c v => by ext i; simp [mul_left_comm] }

theorem mix_apply (v : H2) (i) : mix v i = sign i * v i := rfl

def half : ℂ := ((√2 : ℝ) : ℂ)⁻¹

theorem half_sq : half * half = 1 / 2 := by
  rw [half, ← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem half_conj : conj half = half := by rw [half, map_inv₀, conj_ofReal]

def vac : H2 := (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun _ => half

theorem vac_apply (i) : vac i = half := rfl

theorem vac_norm : ‖vac‖ = 1 := by
  have : ⟪vac, vac⟫_ℂ = 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, vac_apply, RCLike.inner_apply, half_conj, half_sq]; norm_num
  rw [inner_self_eq_norm_sq_to_K] at this
  have k : ‖vac‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact this)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp k

theorem vac_cyclic (v : H2) : v ∈ Submodule.span ℂ {vac, mix vac} := by
  refine Submodule.mem_span_pair.mpr ⟨half * (v 0 + v 1), half * (v 0 - v 1), ?_⟩
  ext i
  have := half_sq
  simp only [PiLp.add_apply, PiLp.smul_apply, mix_apply, vac_apply, smul_eq_mul]
  fin_cases i <;> simp only [sign, Fin.zero_eta, Fin.mk_one, if_true, one_ne_zero, if_false]
  · linear_combination (2 : ℂ) * v 0 * this
  · linear_combination (2 : ℂ) * v 1 * this

/-- The mixture of the two sectors. -/
abbrev two : Theory := theory mix vac

theorem two_operators : Operators two := operators mix vac (fun v w => by
  simp only [PiLp.inner_apply, mix_apply, RCLike.inner_apply, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : conj (sign i) = sign i := by rw [sign]; split_ifs <;> simp
  rw [this]; ring) vac_norm vac_cyclic

/-- The mixture has two independent vacua. -/
theorem two_vacua : ¬ VacuumUnique two := by
  intro h
  have : mix vac ∈ Submodule.span ℂ {vac} := h (mix vac) fun _ => rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have e0 : c * half = 1 * half := h0
  have e1 : c * half = -1 * half := h1
  have hh : half ≠ 0 := fun z => by have := half_sq; rw [z] at this; norm_num at this
  have := e0.symm.trans e1
  have := mul_right_cancel₀ hh this
  norm_num at this

/-- The field takes the value `1` or `-1`. -/
@[reducible] def pure (i : Fin 2) : Sector two :=
  { H := ℂ, U := triv ℂ, Ω := ⟨1, triv_mem _⟩, field := fld (sign i • ContinuousLinearMap.id ℂ ℂ), Q := fun _ => 0,
    Qb := fun _ => 0 }

theorem pure_operators (i) : Operators (pure i).theory := by
  refine operators (sign i • ContinuousLinearMap.id ℂ ℂ) (1 : ℂ) (fun v w => ?_) norm_one fun v => ?_
  · have : conj (sign i) = sign i := by rw [sign]; split_ifs <;> simp
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right, this]
  · exact Submodule.mem_span_pair.mpr ⟨v, 0, by simp⟩

theorem pure_unique (i) : VacuumUnique (pure i).theory := fun v _ =>
  Submodule.mem_span_singleton.mpr ⟨v, mul_one (v : ℂ)⟩

/-- Equal weights. -/
def twoD : Decomposition two where
  Λ := Fin 2
  μ := (2 : ENNReal)⁻¹ • Measure.count
  prob := ⟨by
    rw [Measure.smul_apply, Measure.count_univ]
    simp [ENNReal.inv_mul_cancel]⟩
  F := pure

theorem words_two (l : List (ℂ × Test)) : ∃ r : Fin 2 → ℂ,
    (∀ i, (((l.map fun p => two.field p.1 p.2).prod two.Ω : (triv H2).smooth) : H2) i = r i * half) ∧
    ∀ i, (((l.map fun p => (pure i).field p.1 p.2).prod (pure i).Ω : (triv ℂ).smooth) : ℂ) = r i := by
  induction l with
  | nil => exact ⟨fun _ => 1, fun i => (one_mul half).symm, fun i => rfl⟩
  | cons p l ih =>
    obtain ⟨r, h1, h2⟩ := ih
    refine ⟨fun i => p.1 * int p.2 * (sign i * r i), fun i => ?_, fun i => ?_⟩
    · simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      change (p.1 * int p.2) * (sign i * _) = _
      rw [h1]; ring
    · simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      change (p.1 * int p.2) * (sign i * _) = _
      rw [h2]; rfl

instance : IsFiniteMeasure ((2 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 2))) := by
  have := twoD.prob
  exact inferInstanceAs (IsFiniteMeasure twoD.μ)

theorem two_integrable (f : Fin 2 → ℂ) : Integrable f ((2 : ENNReal)⁻¹ • Measure.count) := Integrable.of_finite

theorem two_bounded : ∀ V : ℂ, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)),
    ∀ᵐ a ∂((2 : ENNReal)⁻¹ • Measure.count : Measure (Fin 2)), ∀ (h : Test) (w : (pure a).U.smooth),
    ‖((pure a).U.energy k ((pure a).field V h w) : (pure a).H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖((pure a).U.energy (k + N) w : (pure a).H)‖ := by
    intro V
    obtain ⟨C, s, C0, b⟩ := int_le
    refine ⟨0, fun k => ⟨‖V‖ * C, s, Eventually.of_forall fun i h w => ?_⟩⟩
    change ‖(((triv ℂ).energy k _ : (triv ℂ).smooth) : ℂ)‖ ≤ _ * ‖(((triv ℂ).energy (k + 0) w : (triv ℂ).smooth) : ℂ)‖
    rw [triv_energy, triv_energy, Module.End.one_apply, Module.End.one_apply]
    change ‖(V * int h) * (sign i * (w.1 : ℂ))‖ ≤ _ * ‖(w.1 : ℂ)‖
    have n : ‖sign i‖ = 1 := by rw [sign]; split_ifs <;> simp
    rw [norm_mul, norm_mul, norm_mul, n, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b h) (norm_nonneg _)

/-- The mixture is the average of its two sectors, with every clause of `Decomposes`. -/
theorem two_decomposes : Decomposes twoD where
  average l _ := by
    refine ⟨two_integrable _, ?_⟩
    obtain ⟨r, h1, h2⟩ := words_two l
    have e1 : vev two l = 1 / 2 * (r 0 + r 1) := by
      rw [vev]
      change ⟪vac, _⟫_ℂ = _
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, vac_apply, half_conj]
      erw [h1 0, h1 1]
      linear_combination (r 0 + r 1) * half_sq
    have e2 (i) : vev (twoD.F i).theory l = r i := by
      rw [vev]
      change ⟪(1 : ℂ), _⟫_ℂ = _
      erw [h2 i]
      simp
    simp only [e1, e2]
    change ∫ a, r a ∂((2 : ENNReal)⁻¹ • Measure.count) = _
    rw [integral_smul_measure, integral_count, Fin.sum_univ_two]
    norm_num [mul_add]
  operators := Eventually.of_forall pure_operators
  unique := Eventually.of_forall pure_unique
  bounded := two_bounded

/-! ### Its central projections -/

open Classical in
/-- Keep the components in `E`. -/
def mask (E : Set (Fin 2)) : H2 →L[ℂ] H2 := LinearMap.toContinuousLinearMap
  { toFun := fun v => (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun i => if i ∈ E then v i else 0
    map_add' := fun v w => by ext i; by_cases h : i ∈ E <;> simp [h]
    map_smul' := fun c v => by ext i; by_cases h : i ∈ E <;> simp [h] }

open Classical in
theorem mask_apply (E) (v : H2) (i) : mask E v i = if i ∈ E then v i else 0 := rfl

open Classical in
theorem mask_mul (E E') (v : H2) : mask E (mask E' v) = mask (E ∩ E') v := by
  ext i
  simp only [mask_apply, Set.mem_inter_iff]
  by_cases h : i ∈ E <;> by_cases h' : i ∈ E' <;> simp [h, h']

open Classical in
theorem mask_univ (v : H2) : mask Set.univ v = v := by ext i; simp [mask_apply]

open Classical in
theorem weight (E : Set (Fin 2)) (r : Fin 2 → ℂ) :
    ∫ a in E, r a ∂((2 : ENNReal)⁻¹ • Measure.count) = 1 / 2 * ((if 0 ∈ E then r 0 else 0) + if 1 ∈ E then r 1 else 0) := by
  rw [← integral_indicator (MeasurableSet.of_discrete), integral_smul_measure, integral_count, Fin.sum_univ_two]
  simp only [Set.indicator_apply]
  rw [ENNReal.toReal_inv, Complex.real_smul]
  norm_num

open Classical in
theorem mask_value (E : Set (Fin 2)) (v : H2) (r : Fin 2 → ℂ) (h : ∀ i, v i = r i * half) :
    ⟪vac, mask E v⟫_ℂ = ∫ a in E, r a ∂((2 : ENNReal)⁻¹ • Measure.count) := by
  rw [weight, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, vac_apply, half_conj, mask_apply, h]
  have := half_sq
  split_ifs
  · linear_combination (r 0 + r 1) * this
  · linear_combination r 0 * this
  · linear_combination r 1 * this
  · ring

open Classical in
/-- The central projections of the mixture. -/
def twoC : Central two where
  Λ := Fin 2
  borel := inferInstance
  μ := (2 : ENNReal)⁻¹ • Measure.count
  prob := twoD.prob
  R := mask
  symm E _ v w := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, mask_apply, RCLike.inner_apply]
    by_cases h0 : (0 : Fin 2) ∈ E <;> by_cases h1 : (1 : Fin 2) ∈ E <;> simp [h0, h1]
  mul E E' _ _ v := mask_mul E E' v
  univ v := mask_univ v
  union E _ d v := by
    have c (i : Fin 2) : HasSum (fun n => mask (E n) v i) (mask (⋃ n, E n) v i) := by
      by_cases h : ∃ n, i ∈ E n
      · obtain ⟨n, hn⟩ := h
        have e : mask (⋃ n, E n) v i = mask (E n) v i := by
          rw [mask_apply, mask_apply, if_pos hn, if_pos (Set.mem_iUnion.mpr ⟨n, hn⟩)]
        rw [e]
        refine hasSum_single n fun m hm => ?_
        rw [mask_apply, if_neg fun hi => Set.disjoint_left.mp (d hm) hi hn]
      · have e : mask (⋃ n, E n) v i = 0 := by rw [mask_apply, if_neg (by simpa using h)]
        rw [e]
        have : (fun n => mask (E n) v i) = fun _ => 0 := funext fun n => by
          rw [mask_apply, if_neg fun hi => h ⟨n, hi⟩]
        rw [this]; exact hasSum_zero
    have := Pi.hasSum.mpr c
    exact this.mapL (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap
  vacuum E _ := by
    have := mask_value E vac (fun _ => 1) fun i => (one_mul half).symm
    change ⟪vac, mask E vac⟫_ℂ = _
    rw [this, integral_const, measureReal_def, Measure.restrict_apply_univ, Complex.real_smul, mul_one]
  trans _ _ _ _ := rfl
  field E _ V h v w e := by
    change (V * int h) • mix w.1 = mask E ((V * int h) • mix v.1)
    have e : w.1 = mask E v.1 := e
    rw [e, map_smul]
    congr 1
    ext i
    simp only [mix_apply, mask_apply]
    split_ifs <;> simp
  total v _ := by
    refine subset_closure ?_
    have hh : half ≠ 0 := fun z => by have := half_sq; rw [z] at this; norm_num at this
    have : v = (v 0 / half) • mask {0} vac + (v 1 / half) • mask {1} vac := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, mask_apply, vac_apply, smul_eq_mul]
      fin_cases i <;> simp [hh]
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨{0}, MeasurableSet.of_discrete, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨{1}, MeasurableSet.of_discrete, rfl⟩))

/-- Its sectors are the two one-dimensional theories, with one vacuum each. -/
theorem two_fibres : FibreLaws twoC pure where
  value l _ := by
    refine ⟨two_integrable _, fun E _ => ?_⟩
    obtain ⟨r, h1, h2⟩ := words_two l
    have := mask_value E _ r h1
    refine Eq.trans ?_ this.symm
    refine integral_congr_ae (Eventually.of_forall fun i => ?_)
    change ⟪(1 : ℂ), _⟫_ℂ = _
    erw [h2 i]
    simp
  fields := Eventually.of_forall fun i => { (pure_operators i).fields with
    dense := by
      refine Metric.dense_iff.mpr fun v ε ε0 => ?_
      have sm : v ∈ (pure i).U.smooth := by
        change ContDiff ℝ ∞ fun _ : E4 => (v : ℂ)
        exact contDiff_const
      obtain ⟨w, hw, h⟩ := (pure_operators i).fields.cyclic ⟨v, sm⟩ 0 ε ε0
      rw [Point.energy_zero, Submodule.coe_sub, ← dist_eq_norm, dist_comm] at h
      exact ⟨w, h, w, hw, rfl⟩ }
  field_lor := Eventually.of_forall fun i => (pure_operators i).relativity.field_lor
  bounded := two_bounded

end LatticeDag.Sectors.Model

