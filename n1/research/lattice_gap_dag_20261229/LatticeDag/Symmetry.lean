import LatticeDag.Exchange

/-!
# Reflections and fermion parity of labels and of lattice polynomials

The reflection `refl μ` in the lattice direction `μ` is antilinear and reverses products. The curvature of `Fields.lean` is a clover and the
differences are centered, so both are symmetric about their site: a lattice polynomial at the site `x` goes to a lattice polynomial at the
reflected site, exactly and without a shift. A direction `μ` gives the sign `-1`, and the gluino goes to `phase • C γ_μ ψ`.
[OA Schedule reflection §5, before (13); OA Antiperiodic hierarchy §4]
-/

noncomputable section

open scoped BigOperators ContDiff
open LatticeGap XuGap.ActualFiniteSU2OverlapU01

namespace LatticeDag.Symmetry

/-- The phase of the reflected gluino. Reflection positivity fixes it: for the free overlap operator and the sign of `orderedWord`
(`⟨ψ ψᵀ⟩ = -A⁻¹`) the matrix `C γ_μ ⟨ψ(r x) ψ(x)ᵀ⟩` is positive in all four directions with phase 1 (checked numerically). The notes have
`i C γ₄` in their own convention. -/
def phase : ℂ := 1

/-- `(-1)^k`, where `k` counts how often `μ` occurs. -/
def sign (μ : Fin 4) (ds : List (Fin 4)) : ℂ := (-1) ^ ds.count μ

def reflFactor (μ : Fin 4) : Factor → Raw
  | (.curv ds ρ σ, a) => sign μ (ρ :: σ :: ds) • FreeAlgebra.ι ℂ (.curv ds ρ σ, a)
  | (.gluino ds α, a) => (phase * sign μ ds) • ∑ β, (chargeSpin * gammaSpin μ) α β • FreeAlgebra.ι ℂ (.gluino ds β, a)

/-- The reflection of a polynomial: antilinear, with reversed products. -/
def refl (μ : Fin 4) : Raw →ₛₗ[starRingEnd ℂ] Raw where
  toFun P := (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).sum fun l z => star z • (l.toList.reverse.map (reflFactor μ)).prod
  map_add' P Q := by
    rw [map_add]
    exact Finsupp.sum_add_index' (by simp) fun l y z => by rw [star_add, add_smul]
  map_smul' c P := by
    rw [map_smul]
    refine (Finsupp.sum_smul_index (by simp)).trans ?_
    rw [Finsupp.smul_sum]
    exact Finsupp.sum_congr fun l _ => by rw [star_mul', mul_smul]; rfl

/-- Fermion parity. -/
def par : Raw →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ fun p => (if Exchange.isGluino p then (-1 : ℂ) else 1) • FreeAlgebra.ι ℂ p

/-! ### The matrices `C γ_μ` -/

/-- The matrix `C γ_μ` over the Gaussian integers. -/
def spinTable : Fin 4 → Fin 4 → Fin 4 → GaussianInt :=
  ![![![0,0,⟨0,1⟩,0], ![0,0,0,⟨0,-1⟩], ![⟨0,1⟩,0,0,0], ![0,⟨0,-1⟩,0,0]],
    ![![0,0,-1,0], ![0,0,0,-1], ![-1,0,0,0], ![0,-1,0,0]],
    ![![0,0,0,⟨0,-1⟩], ![0,0,⟨0,-1⟩,0], ![0,⟨0,-1⟩,0,0], ![⟨0,-1⟩,0,0,0]],
    ![![0,0,0,-1], ![0,0,1,0], ![0,1,0,0], ![-1,0,0,0]]]

theorem spin_table (μ i j : Fin 4) : (chargeSpin * gammaSpin μ) i j = GaussianInt.toComplex (spinTable μ i j) := by
  have hc : chargeSpin = !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chargeSpin, spinJ, gradingSpin, Matrix.mul_apply, Fin.sum_univ_four]
  rw [hc, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [gammaSpin, spinTable, GaussianInt.toComplex_def]

theorem spin_inv (μ : Fin 4) (α γ : Fin 4) :
    ∑ β, star ((chargeSpin * gammaSpin μ) α β) * (chargeSpin * gammaSpin μ) β γ = if α = γ then 1 else 0 := by
  have h : ∀ μ α γ, ∑ β, star (spinTable μ α β) * spinTable μ β γ = if α = γ then 1 else 0 := by decide
  have := congrArg GaussianInt.toComplex (h μ α γ)
  simpa only [spin_table, map_sum, map_mul, GaussianInt.toComplex_star, apply_ite GaussianInt.toComplex, map_one, map_zero] using this

theorem spin_anti {μ ν : Fin 4} (h : μ ≠ ν) (α γ : Fin 4) :
    ∑ β, star ((chargeSpin * gammaSpin ν) α β) * (chargeSpin * gammaSpin μ) β γ =
      -∑ β, star ((chargeSpin * gammaSpin μ) α β) * (chargeSpin * gammaSpin ν) β γ := by
  have h' : ∀ μ ν, μ ≠ ν → ∀ α γ, ∑ β, star (spinTable ν α β) * spinTable μ β γ = -∑ β, star (spinTable μ α β) * spinTable ν β γ := by
    decide
  have := congrArg GaussianInt.toComplex (h' μ ν h α γ)
  simpa only [spin_table, map_sum, map_mul, map_neg, GaussianInt.toComplex_star] using this

/-! ### Words -/

theorem word_nil : word [] = 1 := rfl
theorem word_cons (p : Factor) (l : List Factor) : word (p :: l) = FreeAlgebra.ι ℂ p * word l := by simp [word]
theorem word_append (l l' : List Factor) : word (l ++ l') = word l * word l' := by simp [word]
theorem word_one (p : Factor) : word [p] = FreeAlgebra.ι ℂ p := by simp [word]

theorem equiv_word (l : List Factor) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (word l) = Finsupp.single (FreeMonoid.ofList l) (1 : ℂ) := by
  induction l with
  | nil => rw [word_nil, map_one]; rfl
  | cons i l ih =>
    rw [word_cons, map_mul, ih]
    have : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Factor)) (FreeAlgebra.ι ℂ i) =
        MonoidAlgebra.single (FreeMonoid.of i) (1 : ℂ) := by
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
    rw [this]
    erw [MonoidAlgebra.single_mul_single]
    rw [one_mul]; rfl

theorem coeff_word (l l' : List Factor) : coeff l (word l') = if l' = l then 1 else 0 := by
  rw [coeff, equiv_word]
  by_cases h : l' = l
  · subst h; rw [if_pos rfl]; exact Finsupp.single_eq_same
  · rw [if_neg h]; exact Finsupp.single_eq_of_ne fun e => h (FreeMonoid.ofList.injective e)

/-- The coefficient as a linear map. -/
def coeffL (l : List Factor) : Raw →ₗ[ℂ] ℂ where
  toFun := coeff l
  map_add' P Q := by unfold coeff; rw [map_add]; rfl
  map_smul' c P := by unfold coeff; rw [map_smul]; rfl

/-- The words span the polynomials. -/
theorem mem_word (x : Raw) : x ∈ Submodule.span ℂ (Set.range word) := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], word_nil⟩)
  | grade1 i => exact Submodule.subset_span ⟨[i], word_one i⟩
  | mul a b ha hb =>
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨u ++ v, word_append u v⟩
  | add a b ha hb => exact add_mem ha hb

theorem refl_word (μ : Fin 4) (l : List Factor) : refl μ (word l) = (l.reverse.map (reflFactor μ)).prod := by
  have h : Finsupp.sum (Finsupp.single (FreeMonoid.ofList l) (1 : ℂ))
      (fun l z => star z • (l.toList.reverse.map (reflFactor μ)).prod) = (l.reverse.map (reflFactor μ)).prod := by
    rw [Finsupp.sum_single_index (by rw [star_zero, zero_smul]), star_one, one_smul]; rfl
  rw [← h, ← equiv_word]; rfl

theorem refl_ι (μ : Fin 4) (p : Factor) : refl μ (FreeAlgebra.ι ℂ p) = reflFactor μ p := by
  rw [← word_one, refl_word]; simp

theorem refl_one (μ : Fin 4) : refl μ 1 = 1 := by rw [← word_nil, refl_word]; simp [word]

theorem refl_mul (μ : Fin 4) (P Q : Raw) : refl μ (P * Q) = refl μ Q * refl μ P := by
  induction mem_word P using Submodule.span_induction with
  | zero => simp
  | add x y _ _ h h' => rw [add_mul, map_add, h, h', map_add, mul_add]
  | smul c x _ h => rw [smul_mul_assoc, map_smulₛₗ, h, map_smulₛₗ, mul_smul_comm]
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    induction mem_word Q using Submodule.span_induction with
    | zero => simp
    | add x y _ _ h h' => rw [mul_add, map_add, h, h', map_add, add_mul]
    | smul c x _ h => rw [mul_smul_comm, map_smulₛₗ, h, map_smulₛₗ, smul_mul_assoc]
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [← word_append, refl_word, refl_word, refl_word, List.reverse_append, List.map_append, List.prod_append]

theorem refl_scalar (μ : Fin 4) (c : ℂ) : refl μ (algebraMap ℂ Raw c) = algebraMap ℂ Raw (star c) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, refl_one, Algebra.algebraMap_eq_smul_one]; rfl

theorem par_ι (p : Factor) : par (FreeAlgebra.ι ℂ p) = (if Exchange.isGluino p then (-1 : ℂ) else 1) • FreeAlgebra.ι ℂ p :=
  FreeAlgebra.lift_ι_apply _ _

/-- The sign is real. -/
theorem sign_star (μ : Fin 4) (ds : List (Fin 4)) : star (sign μ ds) = sign μ ds := by simp [sign]
theorem sign_sq (μ : Fin 4) (ds : List (Fin 4)) : sign μ ds * sign μ ds = 1 := by
  rw [sign, ← mul_pow]; simp

/-! ### Relations, dimensions and coefficients -/

theorem reflFactor_curv (μ : Fin 4) (ds : List (Fin 4)) (ρ σ : Fin 4) (a : Fin 3) :
    reflFactor μ (.curv ds ρ σ, a) = sign μ (ρ :: σ :: ds) • FreeAlgebra.ι ℂ (.curv ds ρ σ, a) := rfl
theorem reflFactor_gluino (μ : Fin 4) (ds : List (Fin 4)) (α : Fin 4) (a : Fin 3) : reflFactor μ (.gluino ds α, a) =
    (phase * sign μ ds) • ∑ β, (chargeSpin * gammaSpin μ) α β • FreeAlgebra.ι ℂ (.gluino ds β, a) := rfl

/-- Two reflections of a gluino. -/
theorem refl_gluino (μ ν : Fin 4) (ds : List (Fin 4)) (α : Fin 4) (a : Fin 3) :
    refl μ (reflFactor ν (.gluino ds α, a)) = (sign ν ds * sign μ ds) •
      ∑ γ, (∑ β, star ((chargeSpin * gammaSpin ν) α β) * (chargeSpin * gammaSpin μ) β γ) • FreeAlgebra.ι ℂ (.gluino ds γ, a) := by
  rw [reflFactor_gluino, map_smulₛₗ, map_sum]
  simp only [map_smulₛₗ, refl_ι, reflFactor_gluino, phase, one_mul]
  rw [starRingEnd_apply, sign_star]
  simp only [Finset.sum_smul, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => ?_
  congr 1
  simp only [starRingEnd_apply]; ring

theorem refl_refl (μ : Fin 4) (P : Raw) : refl μ (refl μ P) = P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [refl_scalar, refl_scalar, star_star]
  | grade1 p =>
    obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p
    · rw [refl_ι, reflFactor_curv, map_smulₛₗ, refl_ι, reflFactor_curv, smul_smul, starRingEnd_apply, sign_star, sign_sq, one_smul]
    · rw [refl_ι, refl_gluino, sign_sq, one_smul]
      simp only [spin_inv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  | mul P Q h h' => rw [refl_mul, refl_mul, h, h']
  | add P Q h h' => rw [map_add, map_add, h, h']

theorem par_par (P : Raw) : par (par P) = P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => rw [par_ι, map_smul, par_ι]; split_ifs <;> simp
  | mul P Q h h' => rw [map_mul, map_mul, h, h']
  | add P Q h h' => rw [map_add, map_add, h, h']

theorem par_reflFactor (μ : Fin 4) (p : Factor) :
    par (reflFactor μ p) = (if Exchange.isGluino p then (-1 : ℂ) else 1) • reflFactor μ p := by
  obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p
  · rw [reflFactor_curv, map_smul, par_ι]; simp [Exchange.isGluino]
  · rw [reflFactor_gluino, map_smul, map_sum]
    simp [par_ι, Exchange.isGluino]

theorem refl_par (μ : Fin 4) (P : Raw) : refl μ (par P) = par (refl μ P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [refl_scalar, AlgHom.commutes, AlgHom.commutes, refl_scalar]
  | grade1 p => rw [par_ι, map_smulₛₗ, refl_ι, par_reflFactor]; split_ifs <;> simp
  | mul P Q h h' => rw [map_mul, refl_mul, refl_mul, map_mul, h, h']
  | add P Q h h' => rw [map_add, map_add, map_add, map_add, h, h']

/-- Two reflections commute up to fermion parity. -/
theorem refl_comm {μ ν : Fin 4} (h : μ ≠ ν) (P : Raw) : refl μ (refl ν P) = par (refl ν (refl μ P)) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [refl_scalar, AlgHom.commutes]
  | grade1 p =>
    obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p
    · simp only [refl_ι, reflFactor_curv, map_smulₛₗ, map_smul, par_ι, smul_smul, starRingEnd_apply, sign_star]
      simp [Exchange.isGluino, mul_comm]
    · rw [refl_ι, refl_ι, refl_gluino, refl_gluino, map_smul, map_sum]
      simp only [spin_anti h, map_smul, par_ι, Exchange.isGluino, if_true]
      rw [mul_comm]
      simp
  | mul P Q h h' => rw [refl_mul, refl_mul, refl_mul, refl_mul, map_mul, h, h']
  | add P Q h h' => simp only [map_add, h, h']

/-- The data of a factor that the reflections keep: all but the spin index. -/
def shape : Factor → Factor
  | (.curv ds ρ σ, a) => (.curv ds ρ σ, a)
  | (.gluino ds _, a) => (.gluino ds 0, a)

theorem shape_weight (p : Factor) : (shape p).1.weight = p.1.weight := by obtain ⟨_ | _, a⟩ := p <;> rfl

theorem wordWeight_shape {l l' : List Factor} (h : l'.map shape = l.map shape) : wordWeight l' = wordWeight l := by
  have := congrArg wordWeight h
  simpa [wordWeight, Function.comp_def, shape_weight] using this

theorem finite_shape (m : List Factor) : {l : List Factor | l.map shape = m}.Finite := by
  induction m with
  | nil => exact (Set.finite_singleton []).subset fun l h => by simpa using h
  | cons s m ih =>
    have h1 : {p : Factor | shape p = s}.Finite := by
      refine (Set.finite_range fun α : Option (Fin 4) => match s, α with
        | s, none => s
        | (.curv ds ρ σ, a), some α => (.curv ds ρ σ, a)
        | (.gluino ds _, a), some α => (.gluino ds α, a)).subset ?_
      rintro ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ h
      · exact ⟨none, by simpa [shape] using Eq.symm h⟩
      · obtain rfl : _ = s := h
        exact ⟨some α, rfl⟩
    refine (h1.image2 List.cons ih).subset fun l h => ?_
    obtain _ | ⟨p, l⟩ := l
    · simp at h
    · simp only [Set.mem_setOf_eq, List.map_cons, List.cons.injEq] at h
      exact ⟨p, h.1, l, h.2, rfl⟩

theorem reflFactor_mem (μ : Fin 4) (p : Factor) :
    reflFactor μ p ∈ Submodule.span ℂ {P | ∃ q : Factor, shape q = shape p ∧ P = FreeAlgebra.ι ℂ q} := by
  obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(.gluino ds β, a), rfl, rfl⟩))

theorem prod_mem (μ : Fin 4) (l : List Factor) :
    (l.map (reflFactor μ)).prod ∈ Submodule.span ℂ {P | ∃ m : List Factor, m.map shape = l.map shape ∧ P = word m} := by
  induction l with
  | nil => exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | cons p l ih =>
    have h := Submodule.mul_mem_mul (reflFactor_mem μ p) ih
    rw [Submodule.span_mul_span] at h
    rw [List.map_cons (f := reflFactor μ), List.prod_cons]
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨q :: m, by simp [hq, hm], (word_cons q m).symm⟩

/-- A reflected word is a sum of words with the same shape, in the opposite order. -/
theorem refl_word_mem (μ : Fin 4) (l : List Factor) :
    refl μ (word l) ∈ Submodule.span ℂ {P | ∃ m : List Factor, m.map shape = l.reverse.map shape ∧ P = word m} := by
  rw [refl_word]; exact prod_mem μ _

theorem wordWeight_reverse (l : List Factor) : wordWeight l.reverse = wordWeight l := by
  simp [wordWeight, List.sum_reverse]

theorem par_word (l : List Factor) : par (word l) = (-1 : ℂ) ^ l.countP Exchange.isGluino • word l := by
  induction l with
  | nil => simp [word]
  | cons p l ih =>
    rw [word_cons, map_mul, ih, par_ι, List.countP_cons]
    split_ifs <;> simp [pow_succ]

theorem turn_ι (u : SU2) (p : Factor) : turn u (FreeAlgebra.ι ℂ p) = ∑ b, (adjColor u p.2 b : ℂ) • FreeAlgebra.ι ℂ (p.1, b) :=
  FreeAlgebra.lift_ι_apply _ _

theorem turn_reflFactor (u : SU2) (μ : Fin 4) (p : Factor) :
    turn u (reflFactor μ p) = ∑ b, (adjColor u p.2 b : ℂ) • reflFactor μ (p.1, b) := by
  obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p
  · simp only [reflFactor_curv, map_smul, turn_ι, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _
  · simp only [reflFactor_gluino, map_smul, map_sum, turn_ι, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [smul_smul]; congr 1; ring

theorem turn_refl (u : SU2) (μ : Fin 4) (P : Raw) : turn u (refl μ P) = refl μ (turn u P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [refl_scalar, AlgHom.commutes]
  | grade1 p =>
    rw [refl_ι, turn_reflFactor, turn_ι, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smulₛₗ, refl_ι, Complex.conj_ofReal]
  | mul P Q h h' => rw [refl_mul, map_mul, map_mul, refl_mul, h, h']
  | add P Q h h' => simp only [map_add, h, h']

theorem turn_par (u : SU2) (P : Raw) : turn u (par P) = par (turn u P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p =>
    simp only [par_ι, map_smul, turn_ι, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : Exchange.isGluino (p.1, b) = Exchange.isGluino p := by obtain ⟨_ | _, a⟩ := p <;> rfl
    rw [this, smul_comm]
  | mul P Q h h' => simp only [map_mul, h, h']
  | add P Q h h' => simp only [map_add, h, h']

theorem refl_rawDim (μ : Fin 4) {n : ℕ} {P : Raw} (h : P ∈ rawDim n) : refl μ P ∈ rawDim n := by
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c x _ h => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨l, h0, hw, rfl⟩ := hx
    refine Submodule.span_mono ?_ (refl_word_mem μ l)
    rintro _ ⟨m, hm, rfl⟩
    refine ⟨m, ?_, by rwa [wordWeight_shape hm, wordWeight_reverse], rfl⟩
    rintro rfl
    exact h0 (by simpa using hm)

theorem refl_dim (μ : Fin 4) {n : ℕ} {P : Raw} (h : P ∈ polyDim n) : refl μ P ∈ polyDim n :=
  ⟨refl_rawDim μ h.1, fun u => by rw [turn_refl, h.2 u]⟩

theorem par_rawDim {n : ℕ} {P : Raw} (h : P ∈ rawDim n) : par P ∈ rawDim n := by
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨l, h0, hw, rfl⟩ := hx
    rw [par_word]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, h0, hw, rfl⟩)

theorem par_dim {n : ℕ} {P : Raw} (h : P ∈ polyDim n) : par P ∈ polyDim n :=
  ⟨par_rawDim h.1, fun u => by rw [turn_par, h.2 u]⟩

theorem neg_one_pow_val (k : ℕ) : (-1 : ℂ) ^ (k : ZMod 2).val = (-1) ^ k := by
  rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

/-- An even (odd) polynomial has only words with an even (odd) number of gluinos. -/
theorem rawPar_iff (p : ZMod 2) (P : Raw) : P ∈ Exchange.RawPar p ↔ par P = (-1 : ℂ) ^ p.val • P := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | zero => simp
    | add x y _ _ h h' => rw [map_add, h, h', smul_add]
    | smul c x _ h => rw [map_smul, h, smul_comm]
    | mem x hx =>
      obtain ⟨l, rfl, rfl⟩ := hx
      rw [par_word, neg_one_pow_val]
  · intro h
    have key : ∀ Q : Raw, Q + (-1 : ℂ) ^ p.val • par Q ∈ Exchange.RawPar p := by
      intro Q
      induction mem_word Q using Submodule.span_induction with
      | zero => simp
      | add x y _ _ h h' =>
        convert add_mem h h' using 1
        rw [map_add, smul_add]; abel
      | smul c x _ h =>
        convert Submodule.smul_mem _ c h using 1
        rw [map_smul, smul_add, smul_comm c]
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        rw [par_word, ← neg_one_pow_val (l.countP _), smul_smul]
        by_cases e : (l.countP Exchange.isGluino : ZMod 2) = p
        · exact add_mem (Submodule.subset_span ⟨l, e, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, e, rfl⟩))
        · have : (-1 : ℂ) ^ p.val * (-1) ^ (l.countP Exchange.isGluino : ZMod 2).val = -1 := by
            generalize (l.countP Exchange.isGluino : ZMod 2) = q at e
            fin_cases p <;> fin_cases q <;> simp_all [ZMod.val]
          rw [this, neg_one_smul, add_neg_cancel]; exact zero_mem _
    have h2 := Submodule.smul_mem _ (1 / 2 : ℂ) (key P)
    rw [h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, ← two_smul ℂ P, smul_smul] at h2
    simpa using h2

theorem coeff_of_shape {m : List Factor} {x : Raw} (h : x ∈ Submodule.span ℂ {P | ∃ l : List Factor, l.map shape = m ∧ P = word l})
    {l : List Factor} (hl : l.map shape ≠ m) : coeffL l x = 0 := by
  induction h using Submodule.span_induction with
  | zero => exact map_zero _
  | add x y _ _ h h' => rw [map_add, h, h', add_zero]
  | smul c x _ h => rw [map_smul, h, smul_zero]
  | mem x hx =>
    obtain ⟨l', h', rfl⟩ := hx
    exact (coeff_word l l').trans (if_neg fun e => hl (by rw [← e]; exact h'))

/-- The coefficients of the reflected polynomial are bounded by those of the words with the same weight. -/
theorem refl_coeff (μ : Fin 4) (l : List Factor) : ∃ (C : ℝ) (s : Finset (List Factor)), 0 ≤ C ∧ (∀ l' ∈ s, wordWeight l' = wordWeight l) ∧
    ∀ P, ‖coeff l (refl μ P)‖ ≤ C * ∑ l' ∈ s, ‖coeff l' P‖ := by
  let s := (finite_shape (l.reverse.map shape)).toFinset
  refine ⟨∑ l' ∈ s, ‖coeff l (refl μ (word l'))‖, s, by positivity, fun l' h => ?_, fun P => ?_⟩
  · rw [wordWeight_shape (l := l.reverse) (by simpa [s] using h), wordWeight_reverse]
  have key : coeffL l (refl μ P) = ∑ l' ∈ s, star (coeffL l' P) * coeffL l (refl μ (word l')) := by
    induction mem_word P using Submodule.span_induction with
    | zero => simp
    | add x y _ _ h h' => simp only [map_add, h, h', star_add, add_mul, Finset.sum_add_distrib]
    | smul c x _ h =>
      simp only [map_smulₛₗ, map_smul, h, smul_eq_mul, star_mul', Finset.mul_sum, mul_assoc]; rfl
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      have e : ∀ l', coeffL l' (word m) = if m = l' then 1 else 0 := fun l' => coeff_word l' m
      simp only [e, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · refine coeff_of_shape (refl_word_mem μ m) fun h' => h ?_
        simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq, List.map_reverse] at h' ⊢
        rw [h', List.reverse_reverse]
  change ‖coeffL l (refl μ P)‖ ≤ _
  rw [key, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l' h => ?_)
  rw [norm_mul, norm_star, mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l' => ‖coeff l' P‖) (fun _ _ => norm_nonneg _) h) (norm_nonneg _)

theorem par_coeff (l : List Factor) (P : Raw) : ‖coeff l (par P)‖ = ‖coeff l P‖ := by
  have key : coeffL l (par P) = (-1) ^ l.countP Exchange.isGluino * coeffL l P := by
    induction mem_word P using Submodule.span_induction with
    | zero => simp
    | add x y _ _ h h' => simp only [map_add, h, h', mul_add]
    | smul c x _ h => simp only [map_smul, h, smul_eq_mul]; ring
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      rw [par_word, map_smul, show coeffL l (word m) = _ from coeff_word l m]
      split_ifs with h
      · rw [h]; rfl
      · simp
  change ‖coeffL l (par P)‖ = ‖coeffL l P‖
  rw [key]; simp

/-! ### Conjugation and reversal of the Grassmann algebra -/

/-- The opposite of the Grassmann algebra, with conjugated scalars. -/
def Twisted (n : ℕ) := (Smooth.Grassmann n)ᵐᵒᵖ

instance (n : ℕ) : Ring (Twisted n) := inferInstanceAs (Ring (Smooth.Grassmann n)ᵐᵒᵖ)

instance (n : ℕ) : Algebra ℂ (Twisted n) :=
  RingHom.toAlgebra' ((algebraMap ℂ (Smooth.Grassmann n)ᵐᵒᵖ).comp (starRingEnd ℂ)) fun c x =>
    Algebra.commutes (A := (Smooth.Grassmann n)ᵐᵒᵖ) (starRingEnd ℂ c) x

theorem twisted_smul {n : ℕ} (c : ℂ) (x : Twisted n) :
    MulOpposite.unop (c • x : Twisted n) = star c • MulOpposite.unop x := by
  rw [Algebra.smul_def (A := Twisted n) c x, Algebra.smul_def (A := Smooth.Grassmann n)]
  exact (Algebra.commutes (A := Smooth.Grassmann n) (star c) (MulOpposite.unop x)).symm

/-- `ι v ↦ ι (conj v)`. -/
def flipι (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] Twisted n where
  toFun v := MulOpposite.op (ExteriorAlgebra.ι ℂ (star v))
  map_add' v w := by rw [star_add, map_add]; rfl
  map_smul' c v := by
    apply MulOpposite.unop_injective
    refine Eq.trans ?_ (twisted_smul c _).symm
    simp [star_smul]

/-- The antilinear, order reversing map that fixes the generators. -/
def flipG (n : ℕ) : Smooth.Grassmann n →ₐ[ℂ] Twisted n :=
  ExteriorAlgebra.lift ℂ ⟨flipι n, fun v => MulOpposite.unop_injective (ExteriorAlgebra.ι_sq_zero (star v))⟩

theorem flipG_ι {n : ℕ} (v : Fin n → ℂ) :
    MulOpposite.unop (flipG n (ExteriorAlgebra.ι ℂ v)) = ExteriorAlgebra.ι ℂ (star v) := by
  unfold flipG; rw [ExteriorAlgebra.lift_ι_apply]; rfl

theorem flipG_scalar {n : ℕ} (c : ℂ) :
    MulOpposite.unop (flipG n (algebraMap ℂ _ c)) = algebraMap ℂ (Smooth.Grassmann n) (star c) := by
  rw [AlgHom.commutes]; rfl

/-! ### The reflected smooth field -/

/-- The sign of the direction `ν`. -/
def dirSign (μ ν : Fin 4) : ℝ := if ν = μ then -1 else 1

theorem dirSign_sq (μ ν : Fin 4) : dirSign μ ν * dirSign μ ν = 1 := by unfold dirSign; split_ifs <;> norm_num

/-- The reflection of the coordinate `μ`. -/
def flipR (μ : Fin 4) : R4 ≃L[ℝ] R4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ν => dirSign μ ν * x ν
      invFun := fun x ν => dirSign μ ν * x ν
      map_add' := fun x y => by funext ν; simp [mul_add]
      map_smul' := fun c x => by funext ν; simp [mul_left_comm]
      left_inv := fun x => by funext ν; simp only [← mul_assoc, dirSign_sq, one_mul]
      right_inv := fun x => by funext ν; simp only [← mul_assoc, dirSign_sq, one_mul] }

theorem flipR_apply (μ : Fin 4) (x : R4) (ν : Fin 4) : flipR μ x ν = dirSign μ ν * x ν := rfl

theorem flipR_single (μ ν : Fin 4) : flipR μ (Pi.single ν 1) = dirSign μ ν • (Pi.single ν 1 : R4) := by
  funext κ
  rw [flipR_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : κ = ν
  · subst h; rfl
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

/-- Conjugation of color vectors. -/
def conjC : (Fin 3 → ℂ) ≃L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun _ => Complex.conjCLE

theorem conjC_apply (v : Fin 3 → ℂ) (a : Fin 3) : conjC v a = star (v a) := rfl

/-- The reflection of a color field, with conjugation. -/
def pull (μ : Fin 4) (v : R4 → Fin 3 → ℂ) : R4 → Fin 3 → ℂ := fun x => conjC (v (flipR μ x))

theorem pull_smooth (μ : Fin 4) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (pull μ v) :=
  conjC.contDiff.comp (h.comp (flipR μ).contDiff)

theorem partialD_pull (μ ν : Fin 4) (v : R4 → Fin 3 → ℂ) :
    partialD ν (pull μ v) = fun x => (dirSign μ ν : ℂ) • pull μ (partialD ν v) x := by
  funext x
  have h1 : fderiv ℝ (pull μ v) x = ((conjC : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ)).comp
      ((fderiv ℝ v (flipR μ x)).comp (flipR μ : R4 →L[ℝ] R4))) := by
    have := (flipR μ).comp_right_fderiv (f := v) (x := x)
    rw [← this]
    exact conjC.comp_fderiv
  unfold partialD
  rw [h1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, flipR_single, map_smul]
  funext a
  simp [pull, Complex.real_smul]

theorem partialD_smooth (ν : Fin 4) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (partialD ν v) :=
  (h.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const

/-- A sum with constant coefficients. -/
theorem partialD_comb {ι : Type*} (s : Finset ι) (c : ι → ℂ) {v : ι → R4 → Fin 3 → ℂ} (h : ∀ i, ContDiff ℝ ∞ (v i)) (ν : Fin 4) :
    partialD ν (fun x => ∑ i ∈ s, c i • v i x) = fun x => ∑ i ∈ s, c i • partialD ν (v i) x := by
  funext x
  have hd : ∀ i, DifferentiableAt ℝ (v i) x := fun i => (h i).differentiable (by norm_num) x
  unfold partialD
  rw [fderiv_sum fun i _ => (hd i).const_smul (c i), ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [fderiv_const_smul (hd i)]; rfl

/-- The cross product is linear in the second place. -/
def crossL (u : Fin 3 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun := cross u
  map_add' v w := by funext a; fin_cases a <;> simp [cross] <;> ring
  map_smul' c v := by funext a; fin_cases a <;> simp [cross] <;> ring

theorem cross_comb {ι : Type*} (s : Finset ι) (c : ι → ℂ) (u : Fin 3 → ℂ) (v : ι → Fin 3 → ℂ) :
    cross u (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i • cross u (v i) := by
  change crossL u _ = ∑ i ∈ s, c i • crossL u (v i)
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

theorem cross_conj (v w : Fin 3 → ℂ) : cross (conjC v) (conjC w) = conjC (cross v w) := by
  funext a
  rw [conjC_apply]
  fin_cases a <;> simp [cross, conjC_apply]

theorem cross_smul_left (c : ℂ) (v w : Fin 3 → ℂ) : cross (c • v) w = c • cross v w := by
  funext a
  fin_cases a <;> simp [cross] <;> ring

theorem cross_smul_right (c : ℂ) (v w : Fin 3 → ℂ) : cross v (c • w) = c • cross v w := map_smul (crossL v) c w

theorem cross_smooth {v w : R4 → Fin 3 → ℂ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ fun x => cross (v x) (w x) := by
  rw [contDiff_pi] at hv hw ⊢
  intro a
  fin_cases a
  · exact ((hv 1).mul (hw 2)).sub ((hv 2).mul (hw 1))
  · exact ((hv 2).mul (hw 0)).sub ((hv 0).mul (hw 2))
  · exact ((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))

section
variable (Φ : Smooth)

theorem pot_smooth (ν : Fin 4) : ContDiff ℝ ∞ (Φ.pot ν) :=
  contDiff_pi.2 fun a => Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 (Φ.A_smooth ν) a)

theorem cov_smooth (ν : Fin 4) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (Φ.cov ν v) :=
  (partialD_smooth ν h).add (cross_smooth (pot_smooth Φ ν) h)

theorem covs_smooth (ds : List (Fin 4)) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (Φ.covs ds v) := by
  induction ds with
  | nil => exact h
  | cons ν ds ih => exact cov_smooth Φ ν ih

theorem curvature_smooth (ρ σ : Fin 4) : ContDiff ℝ ∞ (Φ.curvature ρ σ) :=
  ((partialD_smooth ρ (pot_smooth Φ σ)).sub (partialD_smooth σ (pot_smooth Φ ρ))).add (cross_smooth (pot_smooth Φ ρ) (pot_smooth Φ σ))

theorem covs_comb {ι : Type*} (s : Finset ι) (c : ι → ℂ) {v : ι → R4 → Fin 3 → ℂ} (h : ∀ i, ContDiff ℝ ∞ (v i)) (ds : List (Fin 4)) :
    Φ.covs ds (fun x => ∑ i ∈ s, c i • v i x) = fun x => ∑ i ∈ s, c i • Φ.covs ds (v i) x := by
  induction ds with
  | nil => rfl
  | cons ν ds ih =>
    change Φ.cov ν (Φ.covs ds _) = fun x => ∑ i ∈ s, c i • Φ.cov ν (Φ.covs ds (v i)) x
    rw [ih]
    funext x
    unfold Smooth.cov
    rw [partialD_comb s c fun i => covs_smooth Φ ds (h i), cross_comb]
    simp only [smul_add, Finset.sum_add_distrib]

theorem partialD_smul (c : ℂ) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) (ν : Fin 4) :
    partialD ν (fun x => c • v x) = fun x => c • partialD ν v x := by
  simpa using partialD_comb {()} (fun _ => c) (v := fun _ => v) (fun _ => h) ν

theorem covs_smul (c : ℂ) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) (ds : List (Fin 4)) :
    Φ.covs ds (fun x => c • v x) = fun x => c • Φ.covs ds v x := by
  simpa using covs_comb Φ {()} (fun _ => c) (v := fun _ => v) (fun _ => h) ds

/-- The field seen in the mirror. -/
def mirror (μ : Fin 4) : Smooth where
  A ν x a := dirSign μ ν * Φ.A ν (flipR μ x) a
  A_smooth ν := contDiff_const.smul ((Φ.A_smooth ν).comp (flipR μ).contDiff)
  size := Φ.size
  ψ k α := pull μ fun x => ∑ β, (phase * (chargeSpin * gammaSpin μ) α β) • Φ.ψ k β x
  ψ_smooth k _ := pull_smooth μ (ContDiff.sum fun β _ => (Φ.ψ_smooth k β).const_smul _)

theorem mirror_pot (μ ν : Fin 4) : (mirror Φ μ).pot ν = fun x => (dirSign μ ν : ℂ) • pull μ (Φ.pot ν) x := by
  funext x a
  simp [mirror, Smooth.pot, pull, conjC_apply]

theorem mirror_cov (μ ν : Fin 4) (v : R4 → Fin 3 → ℂ) :
    (mirror Φ μ).cov ν (pull μ v) = fun x => (dirSign μ ν : ℂ) • pull μ (Φ.cov ν v) x := by
  funext x
  unfold Smooth.cov
  rw [partialD_pull, mirror_pot]
  simp only [cross_smul_left, ← smul_add]
  congr 1
  simp only [pull, cross_conj, map_add]

theorem sign_cons (μ ν : Fin 4) (ds : List (Fin 4)) : sign μ (ν :: ds) = dirSign μ ν * sign μ ds := by
  unfold sign dirSign
  rw [List.count_cons]
  by_cases h : ν = μ <;> simp [h, pow_succ]

theorem mirror_covs (μ : Fin 4) (ds : List (Fin 4)) {v : R4 → Fin 3 → ℂ} (h : ContDiff ℝ ∞ v) :
    (mirror Φ μ).covs ds (pull μ v) = fun x => sign μ ds • pull μ (Φ.covs ds v) x := by
  induction ds with
  | nil => funext x; simp [Smooth.covs, sign]
  | cons ν ds ih =>
    have e := covs_smul (mirror Φ μ) (sign μ ds) (pull_smooth μ (covs_smooth Φ ds h)) [ν]
    change (mirror Φ μ).cov ν ((mirror Φ μ).covs ds _) = _
    rw [ih]
    refine e.trans ?_
    funext x
    change sign μ ds • (mirror Φ μ).cov ν (pull μ (Φ.covs ds v)) x = _
    rw [mirror_cov, sign_cons, smul_smul, mul_comm]; rfl

theorem mirror_curvature (μ ρ σ : Fin 4) :
    (mirror Φ μ).curvature ρ σ = fun x => (dirSign μ ρ * dirSign μ σ : ℂ) • pull μ (Φ.curvature ρ σ) x := by
  funext x
  unfold Smooth.curvature
  rw [mirror_pot, mirror_pot, partialD_smul _ (pull_smooth μ (pot_smooth Φ σ)), partialD_smul _ (pull_smooth μ (pot_smooth Φ ρ)),
    partialD_pull, partialD_pull]
  simp only [cross_smul_left, cross_smul_right, smul_smul]
  rw [mul_comm (dirSign μ σ : ℂ) (dirSign μ ρ : ℂ), ← smul_sub, ← smul_add]
  congr 1
  simp only [pull, cross_conj, map_add, map_sub]

theorem mirror_factor (μ : Fin 4) (p : Factor) :
    Φ.value (reflFactor μ p) = MulOpposite.unop (flipG Φ.size ((mirror Φ μ).factor p)) := by
  have hv : ∀ q, Φ.value (FreeAlgebra.ι ℂ q) = Φ.factor q := fun q => FreeAlgebra.lift_ι_apply _ _
  obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p
  · change _ = MulOpposite.unop (flipG Φ.size (algebraMap ℂ _ ((mirror Φ μ).covs ds ((mirror Φ μ).curvature ρ σ) 0 a)))
    rw [flipG_scalar, mirror_curvature, covs_smul _ _ (pull_smooth μ (curvature_smooth Φ ρ σ)),
      mirror_covs Φ μ ds (curvature_smooth Φ ρ σ)]
    change Φ.value (sign μ (ρ :: σ :: ds) • FreeAlgebra.ι ℂ (.curv ds ρ σ, a)) = _
    rw [map_smul, hv, sign_cons, sign_cons]
    change _ • algebraMap ℂ _ _ = _
    rw [Algebra.smul_def, ← map_mul]
    congr 1
    simp only [Pi.smul_apply, pull, conjC_apply, map_zero, smul_eq_mul, star_mul', star_star, sign_star]
    simp [mul_assoc]
  · change _ = MulOpposite.unop (flipG Φ.size (ExteriorAlgebra.ι ℂ fun k => (mirror Φ μ).covs ds ((mirror Φ μ).ψ k α) 0 a))
    rw [flipG_ι]
    change Φ.value ((phase * sign μ ds) • ∑ β, (chargeSpin * gammaSpin μ) α β • FreeAlgebra.ι ℂ (.gluino ds β, a)) = _
    simp only [map_smul, map_sum, hv]
    change (phase * sign μ ds) • ∑ β, (chargeSpin * gammaSpin μ) α β • ExteriorAlgebra.ι ℂ (fun k => Φ.covs ds (Φ.ψ k β) 0 a) = _
    simp only [← map_smul, ← map_sum]
    congr 1
    funext k
    change _ = star ((mirror Φ μ).covs ds (pull μ fun x => ∑ β, (phase * (chargeSpin * gammaSpin μ) α β) • Φ.ψ k β x) 0 a)
    rw [mirror_covs Φ μ ds (ContDiff.sum fun β _ => (Φ.ψ_smooth k β).const_smul _), covs_comb Φ _ _ fun β => Φ.ψ_smooth k β]
    simp only [Pi.smul_apply, pull, conjC_apply, map_zero, smul_eq_mul, star_mul', star_star, sign_star, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

theorem mirror_value (μ : Fin 4) (P : Raw) :
    Φ.value (refl μ P) = MulOpposite.unop (flipG Φ.size ((mirror Φ μ).value P)) := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    rw [refl_scalar, AlgHom.commutes, AlgHom.commutes]
    exact (flipG_scalar r).symm
  | grade1 p =>
    rw [refl_ι, mirror_factor]
    exact congrArg (fun x => MulOpposite.unop (flipG Φ.size x)) (FreeAlgebra.lift_ι_apply _ _).symm
  | mul P Q h h' =>
    rw [refl_mul, map_mul, h, h', map_mul]
    exact congrArg MulOpposite.unop (map_mul (flipG Φ.size) _ _).symm
  | add P Q h h' =>
    rw [map_add, map_add, h, h', map_add]
    exact congrArg MulOpposite.unop (map_add (flipG Φ.size) _ _).symm

/-- The field with the opposite gluino. -/
def negate : Smooth where
  A := Φ.A
  A_smooth := Φ.A_smooth
  size := Φ.size
  ψ k α x := (-1 : ℂ) • Φ.ψ k α x
  ψ_smooth k α := (Φ.ψ_smooth k α).const_smul _

theorem negate_value (P : Raw) : Φ.value (par P) = (negate Φ).value P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | grade1 p =>
    rw [par_ι, map_smul]
    refine Eq.trans ?_ (FreeAlgebra.lift_ι_apply _ _).symm
    rw [show Φ.value (FreeAlgebra.ι ℂ p) = Φ.factor p from FreeAlgebra.lift_ι_apply _ _]
    obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p
    · exact one_smul _ _
    · change (-1 : ℂ) • ExteriorAlgebra.ι ℂ (fun k => Φ.covs ds (Φ.ψ k α) 0 a) =
        ExteriorAlgebra.ι ℂ fun k => Φ.covs ds (fun x => (-1 : ℂ) • Φ.ψ k α x) 0 a
      rw [← map_smul]
      congr 1
      funext k
      rw [covs_smul Φ _ (Φ.ψ_smooth k α)]; rfl
  | mul P Q h h' => rw [map_mul, map_mul, h, h', map_mul]
  | add P Q h h' => rw [map_add, map_add, h, h', map_add]

end

theorem mem_zero {P : Raw} : P ∈ classicalZero ↔ ∀ Φ : Smooth, Φ.value P = 0 := by
  simp [classicalZero, Submodule.mem_iInf]

/-- A polynomial that vanishes on all smooth fields still does so after a reflection of the fields. -/
theorem refl_zero (μ : Fin 4) {P : Raw} (h : P ∈ classicalZero) : refl μ P ∈ classicalZero :=
  mem_zero.2 fun Φ => by rw [mirror_value, mem_zero.1 h]; exact congrArg MulOpposite.unop (map_zero (flipG Φ.size))

theorem par_zero {P : Raw} (h : P ∈ classicalZero) : par P ∈ classicalZero :=
  mem_zero.2 fun Φ => by rw [negate_value, mem_zero.1 h]

/-! ### Labels -/

/-- The reflection of classical polynomials. -/
def creflect (μ : Fin 4) : Classical →ₛₗ[starRingEnd ℂ] Classical :=
  classicalZero.mapQ classicalZero (refl μ) fun _ h => refl_zero μ h

/-- The parity of classical polynomials. -/
def cpar : Classical →ₗ[ℂ] Classical := classicalZero.mapQ classicalZero par.toLinearMap fun _ h => par_zero h

theorem creflect_mk (μ : Fin 4) (P : Raw) : creflect μ (classicalZero.mkQ P) = classicalZero.mkQ (refl μ P) := rfl
theorem cpar_mk (P : Raw) : cpar (classicalZero.mkQ P) = classicalZero.mkQ (par P) := rfl

theorem creflect_upTo (μ : Fin 4) {n : ℕ} {x : Classical} (h : x ∈ labelsUpTo n) : creflect μ x ∈ labelsUpTo n := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨refl μ P, refl_dim μ hP, rfl⟩

theorem cpar_upTo {n : ℕ} {x : Classical} (h : x ∈ labelsUpTo n) : cpar x ∈ labelsUpTo n := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨par P, par_dim hP, rfl⟩

theorem creflect_labels (μ : Fin 4) {x : Classical} (h : x ∈ labels) : creflect μ x ∈ labels := by
  have : labels ≤ labels.comap (creflect μ) :=
    iSup_le fun n _ hx => Submodule.mem_iSup_of_mem n (creflect_upTo μ hx)
  exact this h

theorem cpar_labels {x : Classical} (h : x ∈ labels) : cpar x ∈ labels := by
  have : labels ≤ labels.comap cpar := iSup_le fun n _ hx => Submodule.mem_iSup_of_mem n (cpar_upTo hx)
  exact this h

/-- The reflection of labels. -/
def lrefl (μ : Fin 4) : Label →ₛₗ[starRingEnd ℂ] Label :=
  ((creflect μ).comp labels.subtype).codRestrict labels fun V => creflect_labels μ V.2
def lpar : Label →ₗ[ℂ] Label := (cpar.comp labels.subtype).codRestrict labels fun V => cpar_labels V.2
theorem lrefl_mk (μ : Fin 4) (V : Label) (P : Raw) (h : V.1 = classicalZero.mkQ P) : (lrefl μ V).1 = classicalZero.mkQ (refl μ P) := by
  change creflect μ V.1 = _
  rw [h, creflect_mk]
theorem lpar_mk (V : Label) (P : Raw) (h : V.1 = classicalZero.mkQ P) : (lpar V).1 = classicalZero.mkQ (par P) := by
  change cpar V.1 = _
  rw [h, cpar_mk]

/-- Every label comes from a polynomial. -/
theorem exists_raw (V : Label) : ∃ P, V.1 = classicalZero.mkQ P :=
  (classicalZero.mkQ_surjective V.1).imp fun _ h => h.symm

theorem lrefl_lrefl (μ : Fin 4) (V : Label) : lrefl μ (lrefl μ V) = V := by
  obtain ⟨P, h⟩ := exists_raw V
  exact Subtype.ext (by rw [lrefl_mk μ _ _ (lrefl_mk μ V P h), refl_refl, h])
theorem lpar_lpar (V : Label) : lpar (lpar V) = V := by
  obtain ⟨P, h⟩ := exists_raw V
  exact Subtype.ext (by rw [lpar_mk _ _ (lpar_mk V P h), par_par, h])
theorem lrefl_lpar (μ : Fin 4) (V : Label) : lrefl μ (lpar V) = lpar (lrefl μ V) := by
  obtain ⟨P, h⟩ := exists_raw V
  exact Subtype.ext (by rw [lrefl_mk μ _ _ (lpar_mk V P h), lpar_mk _ _ (lrefl_mk μ V P h), refl_par])
theorem lrefl_comm {μ ν : Fin 4} (h : μ ≠ ν) (V : Label) : lrefl μ (lrefl ν V) = lpar (lrefl ν (lrefl μ V)) := by
  obtain ⟨P, hP⟩ := exists_raw V
  exact Subtype.ext (by
    rw [lrefl_mk μ _ _ (lrefl_mk ν V P hP), lpar_mk _ _ (lrefl_mk ν _ _ (lrefl_mk μ V P hP)), refl_comm h])
theorem lrefl_dim (μ : Fin 4) {n : ℕ} {V : Label} (h : V ∈ Label.dim n) : lrefl μ V ∈ Label.dim n := creflect_upTo μ h
theorem lpar_dim {n : ℕ} {V : Label} (h : V ∈ Label.dim n) : lpar V ∈ Label.dim n := cpar_upTo h

end LatticeDag.Symmetry
