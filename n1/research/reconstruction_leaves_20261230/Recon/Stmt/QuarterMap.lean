import LatticeDag.OneMap

/-!
# The quarter turns of the lattice on polynomials, labels and lattice fields

`h` is the quarter turn in the plane of the lattice directions `ρ ≠ σ`: `h e_ρ = e_σ`, `h e_σ = -e_ρ`, the other two directions are fixed. So
`h e_ν = s_ν e_{p ν}` with the exchange `p` of `ρ` and `σ` and `s_σ = -1`. A field at `x` goes to the turned field at `h x`:
* a vector index `ν` goes to `s_ν · p ν`, for the curvature, for its derivatives and for the derivatives of the test function;
* the gluino goes to `S⁻¹ψ`, `S = (1 + γ_σ γ_ρ)/√2`. This `S` is the end of the path `exp(t γ_σ γ_ρ / 2)`, `0 ≤ t ≤ π/2`, and `S γ_ν S⁻¹ = s_ν γ_{p ν}`.
These are the maps of `LatticeDag.Symmetry` for the reflections, with the same proofs; here all maps are linear and keep the order of products.
-/

noncomputable section

open scoped BigOperators ContDiff
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry LatticeDag.OneMap

namespace Recon.Quarter

/-- The matrix `S⁻¹ = (1 - γ_σ γ_ρ)/√2`. -/
def spinT (ρ σ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 - gammaSpin σ * gammaSpin ρ)

/-- The image of a factor. -/
def qFactor (ρ σ : Fin 4) : Factor → Raw
  | (.curv ds a b, c) => sign σ (a :: b :: ds) • FreeAlgebra.ι ℂ (.curv (ds.map (Equiv.swap ρ σ)) (Equiv.swap ρ σ a) (Equiv.swap ρ σ b), c)
  | (.gluino ds α, c) => sign σ ds • ∑ β, spinT ρ σ α β • FreeAlgebra.ι ℂ (.gluino (ds.map (Equiv.swap ρ σ)) β, c)

/-- The quarter turn of polynomials. -/
def quarter (ρ σ : Fin 4) : Raw →ₐ[ℂ] Raw := FreeAlgebra.lift ℂ (qFactor ρ σ)

theorem quarter_ι (ρ σ : Fin 4) (p : Factor) : quarter ρ σ (FreeAlgebra.ι ℂ p) = qFactor ρ σ p := FreeAlgebra.lift_ι_apply _ _

/-! ## Dimensions and colour -/

/-- The words with `k` letters and weight `w`. -/
def Shape (k w : ℕ) : Submodule ℂ Raw := Submodule.span ℂ {P | ∃ l : List Factor, l.length = k ∧ wordWeight l = w ∧ P = word l}

theorem shape_mul {k k' w w' : ℕ} {P Q : Raw} (h : P ∈ Shape k w) (h' : Q ∈ Shape k' w') : P * Q ∈ Shape (k + k') (w + w') := by
  have := Submodule.mul_mem_mul h h'
  rw [Shape, Shape, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨l, h1, h2, rfl⟩, _, ⟨l', h1', h2', rfl⟩, rfl⟩
  exact ⟨l ++ l', by simp [h1, h1'], by simp [wordWeight, ← h2, ← h2'], (word_append l l').symm⟩

theorem ι_shape (p : Factor) : FreeAlgebra.ι ℂ p ∈ Shape 1 p.1.weight :=
  Submodule.subset_span ⟨[p], rfl, by simp [wordWeight], (word_one p).symm⟩

theorem qFactor_shape (ρ σ : Fin 4) (p : Factor) : qFactor ρ σ p ∈ Shape 1 p.1.weight := by
  obtain ⟨⟨ds, a, b⟩ | ⟨ds, α⟩, c⟩ := p
  · refine Submodule.smul_mem _ _ ?_
    simpa [Letter.weight] using ι_shape (.curv (ds.map (Equiv.swap ρ σ)) (Equiv.swap ρ σ a) (Equiv.swap ρ σ b), c)
  · refine Submodule.smul_mem _ _ (sum_mem fun β _ => Submodule.smul_mem _ _ ?_)
    simpa [Letter.weight] using ι_shape (.gluino (ds.map (Equiv.swap ρ σ)) β, c)

theorem quarter_word (ρ σ : Fin 4) (l : List Factor) : quarter ρ σ (word l) ∈ Shape l.length (wordWeight l) := by
  induction l with
  | nil => rw [word_nil, map_one, ← word_nil]; exact Submodule.subset_span ⟨[], rfl, rfl, rfl⟩
  | cons p l ih =>
    rw [word_cons, map_mul, quarter_ι]
    have := shape_mul (qFactor_shape ρ σ p) ih
    rwa [show 1 + l.length = (p :: l).length by simp [add_comm], show p.1.weight + wordWeight l = wordWeight (p :: l) by simp [wordWeight]] at this

theorem quarter_rawDim (ρ σ : Fin 4) {n : ℕ} {P : Raw} (h : P ∈ rawDim n) : quarter ρ σ P ∈ rawDim n := by
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨l, h0, hw, rfl⟩ := hx
    refine Submodule.span_mono ?_ (quarter_word ρ σ l)
    rintro _ ⟨m, h1, h2, rfl⟩
    refine ⟨m, ?_, h2.trans_le hw, rfl⟩
    rintro rfl
    exact h0 (List.length_eq_zero_iff.1 h1.symm)

theorem turn_ι (u) (p : Factor) : turn u (FreeAlgebra.ι ℂ p) = ∑ b, (adjColor u p.2 b : ℂ) • FreeAlgebra.ι ℂ (p.1, b) :=
  FreeAlgebra.lift_ι_apply _ _

theorem turn_quarter (u) (ρ σ : Fin 4) (P : Raw) : turn u (quarter ρ σ P) = quarter ρ σ (turn u P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p =>
    rw [quarter_ι, turn_ι, map_sum]
    simp only [map_smul, quarter_ι]
    obtain ⟨⟨ds, a, b⟩ | ⟨ds, α⟩, c⟩ := p
    · simp only [qFactor, map_smul, turn_ι, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    · simp only [qFactor, map_smul, map_sum, turn_ι, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      simp only [smul_smul]; congr 1; ring
  | mul P Q h h' => simp only [map_mul, h, h']
  | add P Q h h' => simp only [map_add, h, h']

theorem quarter_dim (ρ σ : Fin 4) {n : ℕ} {P : Raw} (h : P ∈ polyDim n) : quarter ρ σ P ∈ polyDim n :=
  ⟨quarter_rawDim ρ σ h.1, fun u => by rw [turn_quarter, h.2 u]⟩

/-! ## The turned smooth field -/

/-- `h x`. -/
def turnR (ρ σ : Fin 4) : R4 →L[ℝ] R4 :=
  ContinuousLinearMap.pi fun ν => dirSign σ (Equiv.swap ρ σ ν) • ContinuousLinearMap.proj (Equiv.swap ρ σ ν)

theorem turnR_apply (ρ σ : Fin 4) (x : R4) (ν : Fin 4) : turnR ρ σ x ν = dirSign σ (Equiv.swap ρ σ ν) * x (Equiv.swap ρ σ ν) := rfl

theorem turnR_single (ρ σ ν : Fin 4) : turnR ρ σ (Pi.single ν 1) = dirSign σ ν • (Pi.single (Equiv.swap ρ σ ν) 1 : R4) := by
  funext κ
  rw [turnR_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : Equiv.swap ρ σ κ = ν
  · subst h; rw [Equiv.swap_apply_self]; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (by rw [e, Equiv.swap_apply_self]), mul_zero, mul_zero]

/-- A colour field at the turned point. -/
def pullT (ρ σ : Fin 4) (v : R4 → Fin 3 → ℂ) : R4 → Fin 3 → ℂ := fun x => v (turnR ρ σ x)

theorem pullT_smooth (ρ σ : Fin 4) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (pullT ρ σ v) := h.comp (turnR ρ σ).contDiff

theorem partialD_pullT (ρ σ ν : Fin 4) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) :
    partialD ν (pullT ρ σ v) = fun x => (dirSign σ ν : ℂ) • pullT ρ σ (partialD (Equiv.swap ρ σ ν) v) x := by
  funext x
  have h1 : fderiv ℝ (pullT ρ σ v) x = (fderiv ℝ v (turnR ρ σ x)).comp (turnR ρ σ) :=
    ((h.differentiable (by norm_num) (turnR ρ σ x)).hasFDerivAt.comp x (turnR ρ σ).hasFDerivAt).fderiv
  unfold partialD
  rw [h1, ContinuousLinearMap.comp_apply, turnR_single, map_smul]
  funext a
  simp [pullT, Complex.real_smul]

section
variable (Φ : Smooth) (ρ σ : Fin 4)

/-- The field seen from the turned axes. -/
def turned : Smooth where
  A ν x a := dirSign σ ν * Φ.A (Equiv.swap ρ σ ν) (turnR ρ σ x) a
  A_smooth ν := contDiff_const.smul ((Φ.A_smooth _).comp (turnR ρ σ).contDiff)
  size := Φ.size
  ψ k α := pullT ρ σ fun x => ∑ β, spinT ρ σ α β • Φ.ψ k β x
  ψ_smooth k _ := pullT_smooth ρ σ (ContDiff.sum fun β _ => (Φ.ψ_smooth k β).const_smul _)

theorem turned_pot (ν : Fin 4) : (turned Φ ρ σ).pot ν = fun x => (dirSign σ ν : ℂ) • pullT ρ σ (Φ.pot (Equiv.swap ρ σ ν)) x := by
  funext x a
  simp [turned, Smooth.pot, pullT]

theorem turned_cov (ν : Fin 4) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) :
    (turned Φ ρ σ).cov ν (pullT ρ σ v) = fun x => (dirSign σ ν : ℂ) • pullT ρ σ (Φ.cov (Equiv.swap ρ σ ν) v) x := by
  funext x
  unfold Smooth.cov
  rw [partialD_pullT ρ σ ν h, turned_pot]
  simp only [cross_smul_left, ← smul_add]
  rfl

theorem turned_covs (ds : List (Fin 4)) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) :
    (turned Φ ρ σ).covs ds (pullT ρ σ v) = fun x => sign σ ds • pullT ρ σ (Φ.covs (ds.map (Equiv.swap ρ σ)) v) x := by
  induction ds with
  | nil => funext x; simp [Smooth.covs, sign]
  | cons ν ds ih =>
    have e := covs_smul (turned Φ ρ σ) (sign σ ds) (pullT_smooth ρ σ (covs_smooth Φ (ds.map (Equiv.swap ρ σ)) h)) [ν]
    change (turned Φ ρ σ).cov ν ((turned Φ ρ σ).covs ds _) = _
    rw [ih]
    refine e.trans ?_
    funext x
    change sign σ ds • (turned Φ ρ σ).cov ν (pullT ρ σ (Φ.covs _ v)) x = _
    rw [turned_cov Φ ρ σ ν (covs_smooth Φ _ h), sign_cons, smul_smul, mul_comm]; rfl

theorem turned_curvature (a b : Fin 4) : (turned Φ ρ σ).curvature a b =
    fun x => (dirSign σ a * dirSign σ b : ℂ) • pullT ρ σ (Φ.curvature (Equiv.swap ρ σ a) (Equiv.swap ρ σ b)) x := by
  funext x
  unfold Smooth.curvature
  rw [turned_pot, turned_pot, partialD_smul _ (pullT_smooth ρ σ (pot_smooth Φ _)), partialD_smul _ (pullT_smooth ρ σ (pot_smooth Φ _)),
    partialD_pullT ρ σ _ (pot_smooth Φ _), partialD_pullT ρ σ _ (pot_smooth Φ _)]
  simp only [cross_smul_left, cross_smul_right, smul_smul]
  rw [mul_comm (dirSign σ b : ℂ) (dirSign σ a : ℂ), ← smul_sub, ← smul_add]
  rfl

theorem turned_factor (p : Factor) : Φ.value (qFactor ρ σ p) = (turned Φ ρ σ).factor p := by
  have hv : ∀ q, Φ.value (FreeAlgebra.ι ℂ q) = Φ.factor q := fun q => FreeAlgebra.lift_ι_apply _ _
  have h0 : ∀ v : R4 → Fin 3 → ℂ, pullT ρ σ v 0 = v 0 := fun v => by simp [pullT]
  obtain ⟨⟨ds, a, b⟩ | ⟨ds, α⟩, c⟩ := p
  · change _ = algebraMap ℂ _ ((turned Φ ρ σ).covs ds ((turned Φ ρ σ).curvature a b) 0 c)
    rw [turned_curvature, covs_smul _ _ (pullT_smooth ρ σ (curvature_smooth Φ _ _)), turned_covs Φ ρ σ ds (curvature_smooth Φ _ _)]
    change Φ.value (sign σ (a :: b :: ds) • FreeAlgebra.ι ℂ _) = _
    rw [map_smul, hv, sign_cons, sign_cons]
    change _ • algebraMap ℂ _ _ = _
    rw [Algebra.smul_def, ← map_mul]
    congr 1
    simp only [Pi.smul_apply, h0, smul_eq_mul]; ring
  · change _ = ExteriorAlgebra.ι ℂ fun k => (turned Φ ρ σ).covs ds ((turned Φ ρ σ).ψ k α) 0 c
    change Φ.value (sign σ ds • ∑ β, spinT ρ σ α β • FreeAlgebra.ι ℂ (.gluino (ds.map (Equiv.swap ρ σ)) β, c)) = _
    simp only [map_smul, map_sum, hv]
    change sign σ ds • ∑ β, spinT ρ σ α β • ExteriorAlgebra.ι ℂ (fun k => Φ.covs (ds.map (Equiv.swap ρ σ)) (Φ.ψ k β) 0 c) = _
    simp only [← map_smul, ← map_sum]
    congr 1
    funext k
    change _ = (turned Φ ρ σ).covs ds (pullT ρ σ fun x => ∑ β, spinT ρ σ α β • Φ.ψ k β x) 0 c
    rw [turned_covs Φ ρ σ ds (ContDiff.sum fun β _ => (Φ.ψ_smooth k β).const_smul _), covs_comb Φ _ _ fun β => Φ.ψ_smooth k β]
    simp only [Pi.smul_apply, h0, smul_eq_mul, Finset.sum_apply]

theorem turned_value (P : Raw) : Φ.value (quarter ρ σ P) = (turned Φ ρ σ).value P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | grade1 p => rw [quarter_ι, turned_factor]; exact (FreeAlgebra.lift_ι_apply _ _).symm
  | mul P Q h h' => rw [map_mul, map_mul, h, h', map_mul]
  | add P Q h h' => rw [map_add, map_add, h, h', map_add]

end

/-- A polynomial that vanishes on all smooth fields still does so after a quarter turn. -/
theorem quarter_zero (ρ σ : Fin 4) {P : Raw} (h : P ∈ classicalZero) : quarter ρ σ P ∈ classicalZero :=
  mem_zero.2 fun Φ => by rw [turned_value, mem_zero.1 h]

/-! ## Labels and lattice fields -/

/-- The quarter turn of classical polynomials. -/
def cquarter (ρ σ : Fin 4) : Classical →ₗ[ℂ] Classical := classicalZero.mapQ classicalZero (quarter ρ σ).toLinearMap fun _ h => quarter_zero ρ σ h

theorem cquarter_mk (ρ σ : Fin 4) (P : Raw) : cquarter ρ σ (classicalZero.mkQ P) = classicalZero.mkQ (quarter ρ σ P) := rfl

theorem cquarter_upTo (ρ σ : Fin 4) {n : ℕ} {x : Classical} (h : x ∈ labelsUpTo n) : cquarter ρ σ x ∈ labelsUpTo n := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨quarter ρ σ P, quarter_dim ρ σ hP, rfl⟩

theorem cquarter_labels (ρ σ : Fin 4) {x : Classical} (h : x ∈ labels) : cquarter ρ σ x ∈ labels := by
  have : labels ≤ labels.comap (cquarter ρ σ) := iSup_le fun n _ hx => Submodule.mem_iSup_of_mem n (cquarter_upTo ρ σ hx)
  exact this h

/-- **The quarter turn of labels**: the lattice action `L(h)`. -/
def lquarter (ρ σ : Fin 4) : Label →ₗ[ℂ] Label := ((cquarter ρ σ).comp labels.subtype).codRestrict labels fun V => cquarter_labels ρ σ V.2

theorem lquarter_mk (ρ σ : Fin 4) (V : Label) (P : Raw) (h : V.1 = classicalZero.mkQ P) : (lquarter ρ σ V).1 = classicalZero.mkQ (quarter ρ σ P) := by
  change cquarter ρ σ V.1 = _
  rw [h, cquarter_mk]

theorem lquarter_dim (ρ σ : Fin 4) {n : ℕ} {V : Label} (h : V ∈ Label.dim n) : lquarter ρ σ V ∈ Label.dim n := cquarter_upTo ρ σ h

/-- The quarter turn of a lattice field: the part with the derivatives `p γ` of the test function goes to `γ`, with the sign of the turned derivatives. -/
def fquarter (ρ σ : Fin 4) : Fam →ₗ[ℂ] Fam where
  toFun F i N := Finsupp.onFinset ((F i N).support.image (List.map (Equiv.swap ρ σ)))
    (fun γ => sign σ (γ.map (Equiv.swap ρ σ)) • quarter ρ σ (F i N (γ.map (Equiv.swap ρ σ)))) fun γ h => by
      refine Finset.mem_image.2 ⟨γ.map (Equiv.swap ρ σ), Finsupp.mem_support_iff.2 fun h0 => h (by simp [h0]), ?_⟩
      simp [List.map_map, Function.comp_def]
  map_add' F G := by funext i N; ext γ; simp
  map_smul' c F := by funext i N; ext γ; simp [smul_comm (sign σ _)]

/-! ## The fourth power is the parity -/

/-- `γ_σ γ_ρ` over the Gaussian integers. -/
def gTable : Fin 4 → Fin 4 → Fin 4 → GaussianInt :=
  ![![![0,0,0,⟨0,-1⟩], ![0,0,⟨0,-1⟩,0], ![0,⟨0,1⟩,0,0], ![⟨0,1⟩,0,0,0]],
    ![![0,0,0,-1], ![0,0,1,0], ![0,1,0,0], ![-1,0,0,0]],
    ![![0,0,⟨0,-1⟩,0], ![0,0,0,⟨0,1⟩], ![⟨0,1⟩,0,0,0], ![0,⟨0,-1⟩,0,0]],
    ![![0,0,1,0], ![0,0,0,1], ![1,0,0,0], ![0,1,0,0]]]

theorem gamma_table (μ i j : Fin 4) : gammaSpin μ i j = GaussianInt.toComplex (gTable μ i j) := by
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [gammaSpin, gTable, GaussianInt.toComplex_def]

theorem gg_sq {ρ σ : Fin 4} (h : ρ ≠ σ) : (gammaSpin σ * gammaSpin ρ) * (gammaSpin σ * gammaSpin ρ) = -1 := by
  have h' : ∀ ρ σ, ρ ≠ σ → ∀ i j, ∑ k, (∑ l, gTable σ i l * gTable ρ l k) * (∑ l, gTable σ k l * gTable ρ l j) = if i = j then -1 else 0 := by decide
  ext i j
  have := congrArg GaussianInt.toComplex (h' ρ σ h i j)
  simp only [Matrix.mul_apply, gamma_table, Matrix.neg_apply, Matrix.one_apply]
  simp only [map_sum, map_mul] at this
  rw [this]; split_ifs <;> simp

theorem spinT_sq {ρ σ : Fin 4} (h : ρ ≠ σ) : spinT ρ σ * spinT ρ σ = -(gammaSpin σ * gammaSpin ρ) := by
  have s : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [spinT, smul_mul_smul_comm, s, sub_mul, mul_sub, mul_sub, gg_sq h]
  simp only [one_mul, mul_one]
  module

theorem spinT_four {ρ σ : Fin 4} (h : ρ ≠ σ) : spinT ρ σ * (spinT ρ σ * (spinT ρ σ * spinT ρ σ)) = -1 := by
  rw [← mul_assoc, spinT_sq h, neg_mul_neg, gg_sq h]

theorem count_swap (ρ σ : Fin 4) (ds : List (Fin 4)) : (ds.map (Equiv.swap ρ σ)).count σ = ds.count ρ := by
  have := List.count_map_of_injective ds _ (Equiv.swap ρ σ).injective ρ
  rwa [Equiv.swap_apply_left] at this

theorem sign_swap (ρ σ : Fin 4) (ds : List (Fin 4)) : sign σ (ds.map (Equiv.swap ρ σ)) = sign ρ ds := by rw [sign, count_swap, sign]

theorem map_swap_swap (ρ σ : Fin 4) (ds : List (Fin 4)) : (ds.map (Equiv.swap ρ σ)).map (Equiv.swap ρ σ) = ds := by
  simp [List.map_map, Function.comp_def]

theorem quarter_gluino (ρ σ : Fin 4) (ds : List (Fin 4)) (c : Fin 3) (m : Fin 4 → ℂ) :
    quarter ρ σ (∑ β, m β • FreeAlgebra.ι ℂ (.gluino ds β, c)) =
      sign σ ds • ∑ β, Matrix.vecMul m (spinT ρ σ) β • FreeAlgebra.ι ℂ (.gluino (ds.map (Equiv.swap ρ σ)) β, c) := by
  simp only [map_sum, map_smul, quarter_ι, qFactor, Finset.smul_sum, Matrix.vecMul, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [smul_smul]; congr 1; ring

theorem quarter_curv (ρ σ a b : Fin 4) (ds : List (Fin 4)) (c : Fin 3) : quarter ρ σ (quarter ρ σ (FreeAlgebra.ι ℂ (.curv ds a b, c))) =
    (sign σ (a :: b :: ds) * sign ρ (a :: b :: ds)) • FreeAlgebra.ι ℂ (.curv ds a b, c) := by
  have e : ∀ l : List (Fin 4), sign σ (l.map (Equiv.swap ρ σ)) = sign ρ l := sign_swap ρ σ
  have := e (a :: b :: ds)
  simp only [List.map_cons] at this
  rw [quarter_ι, qFactor, map_smul, quarter_ι, qFactor, this, smul_smul, map_swap_swap, Equiv.swap_apply_self, Equiv.swap_apply_self]

theorem quarter_four {ρ σ : Fin 4} (h : ρ ≠ σ) (P : Raw) : quarter ρ σ (quarter ρ σ (quarter ρ σ (quarter ρ σ P))) = par P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p =>
    obtain ⟨⟨ds, a, b⟩ | ⟨ds, α⟩, c⟩ := p
    · rw [quarter_curv, map_smul, map_smul, quarter_curv, smul_smul, par_ι]
      congr 1
      have h1 := Symmetry.sign_sq σ (a :: b :: ds)
      have h2 := Symmetry.sign_sq ρ (a :: b :: ds)
      simp only [Exchange.isGluino, Bool.false_eq_true, if_false]
      linear_combination (sign ρ (a :: b :: ds) * sign ρ (a :: b :: ds)) * h1 + h2
    · have e : FreeAlgebra.ι ℂ ((.gluino ds α, c) : Factor) = ∑ β, (Pi.single α 1 : Fin 4 → ℂ) β • FreeAlgebra.ι ℂ ((.gluino ds β, c) : Factor) := by
        simp [Pi.single_apply]
      have h1 := Symmetry.sign_sq σ ds
      have h2 := Symmetry.sign_sq ρ ds
      rw [par_ι, e]
      simp only [quarter_gluino, map_smul, map_swap_swap, sign_swap, smul_smul, Matrix.vecMul_vecMul]
      rw [show sign σ ds * sign ρ ds * sign σ ds * sign ρ ds = 1 by linear_combination (sign ρ ds * sign ρ ds) * h1 + h2, one_smul,
        mul_assoc, mul_assoc, spinT_four h]
      simp [Exchange.isGluino, Pi.single_apply, Matrix.vecMul_neg]
  | mul P Q h h' => simp only [map_mul, h, h']
  | add P Q h h' => simp only [map_add, h, h']

/-- Four quarter turns are the parity of labels. -/
theorem lquarter_four {ρ σ : Fin 4} (h : ρ ≠ σ) (V : Label) : lquarter ρ σ (lquarter ρ σ (lquarter ρ σ (lquarter ρ σ V))) = lpar V := by
  obtain ⟨P, hP⟩ := exists_raw V
  exact Subtype.ext (by
    rw [lquarter_mk _ _ _ _ (lquarter_mk _ _ _ _ (lquarter_mk _ _ _ _ (lquarter_mk ρ σ V P hP))), quarter_four h, lpar_mk V P hP])

end Recon.Quarter
