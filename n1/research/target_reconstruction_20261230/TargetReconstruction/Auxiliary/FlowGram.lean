import TargetReconstruction.Statements.AuxiliarySplit

namespace TargetReconstruction.Step05
open Matrix Paper Module
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace FlowGram
set_option linter.unusedSectionVars false

/-- Weak solutions of a constant finite-dimensional system agree for positive times. -/
lemma unique {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (L : E →ₗ[ℂ] E) (f g : ℝ → E)
    (hf : ∀ (φ : E →ₗ[ℂ] ℂ) u, HasDerivAt (fun t => φ (f t)) (φ (L (f u))) u)
    (hg : ∀ (φ : E →ₗ[ℂ] ℂ) u, HasDerivAt (fun t => φ (g t)) (φ (L (g u))) u)
    (he : f 0 = g 0) {u : ℝ} (hu : 0 ≤ u) : f u = g u := by
  let b := Module.finBasis ℂ E
  let e := b.equivFun
  let C := (e.toLinearMap ∘ₗ L ∘ₗ e.symm.toLinearMap).toContinuousLinearMap
  have hd (w : ℝ → E)
      (hw : ∀ (φ : E →ₗ[ℂ] ℂ) u, HasDerivAt (fun t => φ (w t)) (φ (L (w u))) u)
      (t : ℝ) : HasDerivAt (fun t => e (w t)) (C (e (w t))) t := by
    change HasDerivAt _ (e (L (e.symm (e (w t))))) t
    rw [e.symm_apply_apply]
    exact hasDerivAt_pi.mpr fun i => hw (b.coord i) t
  apply e.injective
  exact ODE_solution_unique (v := fun _ => C) (fun _ => C.lipschitz)
    (fun t _ => (hd f hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hd f hf t).hasDerivWithinAt)
    (fun t _ => (hd g hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hd g hg t).hasDerivWithinAt) (congrArg e he) (Set.right_mem_Icc.mpr hu)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {c : ℕ}

/-- Matrix generator, with complex scalars for applying weak functionals. -/
def gen (G : Matrix κ κ ℂ) (V : Fin c → Matrix κ κ ℂ) :
    Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun M := G * M + M * Gᴴ + ∑ e, V e * M * (V e)ᴴ
  map_add' := by
    intro M N
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro t M
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add, Finset.smul_sum]

lemma trajectory {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : E →L[ℝ] E) (X : E) : ∃ M : ℝ → E, M 0 = X ∧ ∀ u, HasDerivAt M (C (M u)) u := by
  let M := fun u : ℝ => NormedSpace.exp (u • C) X
  have h0 : M 0 = X := by simp [M]
  have hd (u : ℝ) : HasDerivAt M (C (M u)) u := by
    simpa only [map_zero, add_zero, mul_apply_eq_comp] using!
      (hasDerivAt_exp_smul_const' C u).clm_apply (hasDerivAt_const u X)
  exact ⟨M, h0, hd⟩

lemma solution (g2 : MatrixFlow) (G : Matrix κ κ ℂ) (V : Fin c → Matrix κ κ ℂ)
    (X : Matrix κ κ ℂ) (hx : X.PosSemidef) :
    ∃ M : ℝ → Matrix κ κ ℂ, M 0 = X ∧ (∀ u, 0 ≤ u → (M u).PosSemidef) ∧
      ∀ (φ : Matrix κ κ ℂ →ₗ[ℂ] ℂ) u,
        HasDerivAt (fun t => φ (M t)) (φ (gen G V (M u))) u := by
  let C := ((gen G V).restrictScalars ℝ).toContinuousLinearMap
  obtain ⟨M, h0, hd⟩ := trajectory C X
  have hw (φ : Matrix κ κ ℂ →ₗ[ℂ] ℂ) (u : ℝ) :
      HasDerivAt (fun t => φ (M t)) (φ (gen G V (M u))) u :=
    (φ.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (hd u)
  exact ⟨M, h0, g2 κ c G V M (fun a b => hw (Matrix.entryLinearMap ℂ ℂ a b))
    (h0.symm ▸ hx), hw⟩

section Coordinates
variable {E : Type} [AddCommGroup E] [Module ℂ E] (b : Basis κ ℂ E)

/-- A product with the left argument conjugated. -/
def pair (x y : E) : Matrix κ κ ℂ := vecMulVec (b.equivFun y) (star (b.equivFun x))

lemma pair_left (T : E →ₗ[ℂ] E) (x y : E) :
    pair b x y * (LinearMap.toMatrix b b T)ᴴ = pair b (T x) y := by
  unfold pair
  rw [vecMulVec_mul, ← star_mulVec]
  congr 2
  exact LinearMap.toMatrix_mulVec_repr b b T x

lemma pair_right (T : E →ₗ[ℂ] E) (x y : E) :
    LinearMap.toMatrix b b T * pair b x y = pair b x (T y) := by
  unfold pair
  rw [mul_vecMulVec]
  exact congrArg (fun v => vecMulVec v (star (b.equivFun x)))
    (LinearMap.toMatrix_mulVec_repr b b T y)

lemma decompose (M : Matrix κ κ ℂ) (h : M.PosSemidef) :
    ∃ x : κ → E, M = ∑ k, pair b (x k) (x k) := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun k => b.equivFun.symm (star (B k)), ?_⟩
  ext i j
  simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.sum_apply, pair,
    LinearEquiv.apply_symm_apply, star_star, vecMulVec_apply, Pi.star_apply, conjTranspose_apply]

end Coordinates

variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (A : Subalgebra ℂ (Grass n))

/-- One parity subspace of the given algebra. -/
def sector (s : ℤˣ) : Submodule ℂ (Grass n) where
  carrier := {x | x ∈ A ∧ OfParity s x}
  zero_mem' := ⟨A.zero_mem, by simp [OfParity]⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨A.add_mem hx hy, by rw [OfParity, map_add, hx', hy', smul_add]⟩
  smul_mem' := by
    rintro z x ⟨hx, hx'⟩
    exact ⟨A.smul_mem hx z, by rw [OfParity, map_smul, hx', smul_comm]⟩

abbrev Space (ι : Type) := (s : ℤˣ) → ι → sector A s

def ev (s : ℤˣ) (i : ι) : Space A ι →ₗ[ℂ] Grass n :=
  (sector A s).subtype ∘ₗ LinearMap.proj i ∘ₗ LinearMap.proj s

lemma ev_mem (s : ℤˣ) (i : ι) (x : Space A ι) :
    ev A s i x ∈ A ∧ OfParity s (ev A s i x) := (x s i).property

/-- Lift a family of operators that permutes the two sectors. -/
def lift (p : ℤˣ → ℤˣ) (T : ι → Grass n →ₗ[ℂ] Grass n)
    (h : ∀ i s, ∀ x ∈ A, OfParity (p s) x → T i x ∈ A ∧ OfParity s (T i x)) :
    Space A ι →ₗ[ℂ] Space A ι where
  toFun x s i := ⟨T i (ev A (p s) i x),
    h i s _ (ev_mem A _ _ x).1 (ev_mem A _ _ x).2⟩
  map_add' x y := by
    funext s i
    apply Subtype.ext
    exact (T i ∘ₗ ev A (p s) i).map_add x y
  map_smul' z x := by
    funext s i
    apply Subtype.ext
    exact (T i ∘ₗ ev A (p s) i).map_smul z x

variable (θ : Grass n → Grass n)
    (b : Basis κ ℂ (Space A ι))

/-- Only equal parities enter the product. -/
def prod (i j : ι) (x y : Space A ι) : Grass n :=
  ∑ s, θ (ev A s i x) * ev A s j y

def readout (i j : ι) : Matrix κ κ ℂ →ₗ[ℂ] Grass n where
  toFun M := ∑ s, ∑ a, ∑ d, M d a • (θ (ev A s i (b a)) * ev A s j (b d))
  map_add' := by
    intro M N
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro z M
    simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

lemma read_pair (ha : ∀ x y, θ (x + y) = θ x + θ y)
    (hs : ∀ (z : ℂ) x, θ (z • x) = conj z • θ x)
    (i j : ι) (x y : Space A ι) :
    readout A θ b i j (pair b x y) = prod A θ i j x y := by
  let f : Grass n →+ Grass n := {
    toFun := θ
    map_zero' := by simpa using hs 0 0
    map_add' := ha }
  have he (s : ℤˣ) (i : ι) (x : Space A ι) :
      ev A s i x = ∑ a, b.equivFun x a • ev A s i (b a) := by
    conv_lhs => rw [← LinearEquiv.symm_apply_apply b.equivFun x]
    rw [Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul]
  have ht (s : ℤˣ) :
      θ (ev A s i x) = ∑ a, conj (b.equivFun x a) • θ (ev A s i (b a)) := by
    change f (ev A s i x) = _
    rw [he, map_sum]
    exact Finset.sum_congr rfl fun a _ => hs _ _
  simp only [readout, LinearMap.coe_mk, AddHom.coe_mk, pair, vecMulVec_apply, Pi.star_apply,
    Complex.star_def, prod, ht, he _ j y, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]

lemma all_pairs (M : Matrix κ κ ℂ) : ∃ x y : κ → Space A ι, M = ∑ k, pair b (x k) (y k) := by
  refine ⟨fun k => b.equivFun.symm (star (M k)), fun k => b.equivFun.symm (Pi.single k 1), ?_⟩
  ext i j
  simp only [Matrix.sum_apply, pair, LinearEquiv.apply_symm_apply, star_star, vecMulVec_apply,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The split equation on products lifts to a linear equation on all matrices. -/
lemma intertwine (ha : ∀ x y, θ (x + y) = θ x + θ y)
    (hs : ∀ (z : ℂ) x, θ (z • x) = conj z • θ x)
    (i j : ι) (L : Grass n →ₗ[ℂ] Grass n)
    (D : Space A ι →ₗ[ℂ] Space A ι) (V : Fin c → Space A ι →ₗ[ℂ] Space A ι)
    (h : ∀ x y, L (prod A θ i j x y) =
      prod A θ i j (D x) y + prod A θ i j x (D y) + ∑ e, prod A θ i j (V e x) (V e y))
    (M : Matrix κ κ ℂ) :
    readout A θ b i j (gen (LinearMap.toMatrix b b D)
      (fun e => LinearMap.toMatrix b b (V e)) M) = L (readout A θ b i j M) := by
  obtain ⟨x, y, rfl⟩ := all_pairs A b M
  rw [map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [gen, LinearMap.coe_mk, AddHom.coe_mk, pair_right, pair_left, map_add, map_sum,
    read_pair A θ b ha hs, h]
  rw [add_comm (prod A θ i j (x k) _)]

lemma split_prod (L : ι → ι → Grass n →ₗ[ℂ] Grass n) (h : SplitBy θ A L) :
    ∃ (c : ℕ) (D : Space A ι →ₗ[ℂ] Space A ι) (V : Fin c → Space A ι →ₗ[ℂ] Space A ι),
      ∀ i j x y, L i j (prod A θ i j x y) =
        prod A θ i j (D x) y + prod A θ i j x (D y) + ∑ e, prod A θ i j (V e x) (V e y) := by
  obtain ⟨c, D, V, hm, hl⟩ := h
  have hv (e : Fin c) (i : ι) (s : ℤˣ) (x : Grass n) (hx : x ∈ A) (hp : OfParity (-s) x) :
      V e i x ∈ A ∧ OfParity s (V e i x) := by
    simpa only [neg_neg] using (hm i (-s) x hx hp).2 e
  refine ⟨c, lift A id D (fun i s x hx hp => (hm i s x hx hp).1),
    fun e => lift A Neg.neg (V e) (hv e), ?_⟩
  intro i j x y
  have he (s : ℤˣ) := hl i j s _ (ev_mem A s i x).1 _ (ev_mem A s j y).1
    (ev_mem A s i x).2 (ev_mem A s j y).2
  simp only [prod, map_sum, he, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact (Equiv.sum_comp (Equiv.neg ℤˣ) (fun s =>
    θ (V e i (ev A s i x)) * V e j (ev A s j y))).symm

lemma initial (ha : ∀ x y, θ (x + y) = θ x + θ y)
    (hs : ∀ (z : ℂ) x, θ (z • x) = conj z • θ x)
    (Φ : ι → ι → Grass n) (h : Gram θ A Φ) :
    ∃ X : Matrix κ κ ℂ, X.PosSemidef ∧ ∀ i j, Φ i j = readout A θ b i j X := by
  classical
  obtain ⟨k, s, Y, hy, he⟩ := h
  let Z (a : Fin k) : ι → sector A (s a) := fun i => ⟨Y a i, hy a i⟩
  let x (a : Fin k) : Space A ι := Pi.single (s a) (Z a)
  refine ⟨∑ a, pair b (x a) (x a), posSemidef_sum _ (fun a _ =>
    posSemidef_vecMulVec_self_star (b.equivFun (x a))), ?_⟩
  intro i j
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [read_pair A θ b ha hs, prod, Finset.sum_eq_single (s a)]
  · have hz (i : ι) : ev A (s a) i (x a) = Y a i := by
      change ((x a (s a) i : sector A (s a)) : Grass n) = _
      simp only [x, Pi.single_eq_same, Z]
    rw [hz, hz]
  · intro t _ ht
    have hz : ev A t j (x a) = 0 := by
      change ((x a t j : sector A t) : Grass n) = _
      rw [show x a t = 0 from Pi.single_eq_of_ne ht _]
      rfl
    rw [hz, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma extract (ha : ∀ x y, θ (x + y) = θ x + θ y)
    (hs : ∀ (z : ℂ) x, θ (z • x) = conj z • θ x)
    (M : Matrix κ κ ℂ) (hm : M.PosSemidef) (Φ : ι → ι → Grass n)
    (he : ∀ i j, Φ i j = readout A θ b i j M) : Gram θ A Φ := by
  obtain ⟨x, rfl⟩ := decompose b M hm
  let e := (Fintype.equivFin (κ × ℤˣ)).symm
  refine ⟨_, fun a => (e a).2, fun a i => ev A (e a).2 i (x (e a).1),
    fun a i => ev_mem A _ _ _, ?_⟩
  intro i j
  rw [he, map_sum]
  simp only [read_pair A θ b ha hs, prod]
  exact (Fintype.sum_prod_type (fun a : κ × ℤˣ =>
    θ (ev A a.2 i (x a.1)) * ev A a.2 j (x a.1))).symm.trans
      (e.sum_comp (fun a : κ × ℤˣ => θ (ev A a.2 i (x a.1)) * ev A a.2 j (x a.1))).symm

end FlowGram

open FlowGram in
theorem flowGram (g2 : MatrixFlow) : FlowGram := by
  intro n ι _ _ _ _ θ A L Φ ha hs hl hd h0 u hu
  classical
  let b := Module.finBasis ℂ (Space A ι)
  obtain ⟨c, D, V, he⟩ := split_prod A θ L hl
  obtain ⟨X, hx, hi⟩ := initial A θ b ha hs (Φ 0) h0
  obtain ⟨M, hm, hp, hw⟩ := solution g2 (LinearMap.toMatrix b b D)
    (fun e => LinearMap.toMatrix b b (V e)) X hx
  apply extract A θ b ha hs (M u) (hp u hu)
  intro i j
  refine unique (L i j) (fun t => Φ t i j) (fun t => readout A θ b i j (M t))
    (hd i j) ?_ (by rw [hm, hi]) hu
  intro φ t
  rw [← intertwine A θ b ha hs i j (L i j) D V (he i j)]
  exact hw (φ ∘ₗ readout A θ b i j) t

example (g2 : MatrixFlow) : FlowGram := flowGram g2
end
end TargetReconstruction.Step05
