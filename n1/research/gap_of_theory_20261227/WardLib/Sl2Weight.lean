import WardDag.Terms
/-!
# Polynomial representations of `SL(2,ℂ)`: weights and highest weight vectors

Elementary: no Lie algebra. `σ A` has matrix elements that are polynomials in the entries of `A`, and the
representation space is locally finite. Used for the basis of spin tensors.
-/
noncomputable section
open Complex Matrix
namespace GoT.WardLib.Sl2
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem dual_zero {v : V} (h : ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ v = 0) : v = 0 := (Module.forall_dual_apply_eq_zero_iff ℂ v).mp h

/-- Independence of the characters `z ↦ z ^ k`, with vectors as coefficients. -/
theorem zpow_zero {s : Finset ℤ} {Y : ℤ → V} (h : ∀ z : ℂˣ, ∑ k ∈ s, ((z ^ k : ℂˣ) : ℂ) • Y k = 0) :
    ∀ k ∈ s, Y k = 0 := by
  intro k hk
  refine dual_zero fun ℓ => ?_
  let χ : ℤ → (ℂˣ →* ℂ) := fun k => (Units.coeHom ℂ).comp (zpowGroupHom k)
  have inj : Function.Injective χ := by
    intro a b e
    have := DFunLike.congr_fun e (Units.mk0 (2:ℂ) two_ne_zero)
    simp only [χ, MonoidHom.comp_apply, zpowGroupHom_apply, Units.coeHom_apply, Units.val_zpow_eq_zpow_val,
      Units.val_mk0] at this
    have h2 : ((2:ℝ) ^ a) = 2 ^ b := by
      apply Complex.ofReal_injective; push_cast; exact this
    exact zpow_right_injective₀ (by norm_num) (by norm_num) h2
  have li := (linearIndependent_monoidHom ℂˣ ℂ).comp χ inj
  rw [linearIndependent_iff'] at li
  refine li s (fun k => ℓ (Y k)) ?_ k hk
  funext z
  have := congrArg ℓ (h z)
  simpa [χ, mul_comm] using this

/-- Functions with values in a finite-dimensional space inherit an expansion from their coordinates. -/
theorem vec_expand {ι κ : Type*} {W : Submodule ℂ V} [FiniteDimensional ℂ W] {F : ι → V} (hF : ∀ x, F x ∈ W)
    (e : κ → ι → ℂ) (h : ∀ ℓ : V →ₗ[ℂ] ℂ, (fun x => ℓ (F x)) ∈ Submodule.span ℂ (Set.range e)) :
    ∃ (s : Finset κ) (X : κ → V), (∀ k, X k ∈ W) ∧ ∀ x, F x = ∑ k ∈ s, e k x • X k := by
  classical
  let b := Module.finBasis ℂ W
  choose c hc using fun i => LinearMap.exists_extend (b.coord i)
  have hc' (i) (x : W) : c i x = b.repr x i := by rw [← Basis.coord_apply, ← hc i]; rfl
  choose a ha using fun i => (Finsupp.mem_span_range_iff_exists_finsupp).mp (h (c i))
  refine ⟨Finset.univ.biUnion fun i => (a i).support, fun k => ∑ i, a i k • (b i : V),
    fun k => Submodule.sum_mem _ fun i _ => W.smul_mem _ (b i).2, fun x => ?_⟩
  have k := congrArg (Subtype.val : W → V) (b.sum_repr ⟨F x, hF x⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, ← hc'] at k
  rw [← k]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have q := congrFun (ha i) x
  rw [Finsupp.sum, Finset.sum_apply] at q
  rw [← q]
  refine (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i => (a i).support) (Finset.mem_univ i))
    fun j _ hj => ?_).trans (Finset.sum_congr rfl fun j _ => ?_)
  · simp [Finsupp.not_mem_support_iff.mp hj]
  · simp [mul_comm]

/-- A polynomial in functions of an algebra of characters is again a combination of characters. -/
theorem poly_span {ι κ J : Type*} [AddMonoid κ] (e : κ → ι → ℂ) (e0 : e 0 = 1) (em : ∀ a b, e a * e b = e (a + b))
    (g : J → ι → ℂ) (hg : ∀ j, g j ∈ Submodule.span ℂ (Set.range e)) (p : MvPolynomial J ℂ) :
    (fun x => p.eval fun j => g j x) ∈ Submodule.span ℂ (Set.range e) := by
  let A : Subalgebra ℂ (ι → ℂ) := (Submodule.span ℂ (Set.range e)).toSubalgebra
    (e0 ▸ Submodule.subset_span ⟨0, rfl⟩) fun x y hx hy => by
      have := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨a + b, (em a b).symm⟩
  change _ ∈ A
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact A.algebraMap_mem a
  | add p q hp hq => simp only [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact A.mul_mem hp (hg i)

def dg (z : ℂˣ) : SL2 := ⟨!![(z : ℂ), 0; 0, ((z⁻¹ : ℂˣ) : ℂ)], by simp [Matrix.det_fin_two]⟩
def up (t : ℂ) : SL2 := ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩
def lo (t : ℂ) : SL2 := ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩
def wl : SL2 := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem dg_mul (z y : ℂˣ) : dg (z * y) = dg z * dg y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
theorem dg_one : dg 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [dg]
theorem up_zero : up 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [up]
theorem lo_zero : lo 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [lo]
theorem dg_up (z : ℂˣ) (t : ℂ) : dg z * up t = up (z ^ 2 * t) * dg z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, up, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp; ring
theorem dg_lo (z : ℂˣ) (t : ℂ) : dg z * lo (z ^ 2 * t) = lo t * dg z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, lo, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp; ring
theorem dg_wl (z : ℂˣ) : dg z * wl = wl * dg z⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, wl, Matrix.mul_apply, Fin.sum_univ_two]
theorem lo_eq (t : ℂˣ) : lo t = up (t⁻¹ : ℂˣ) * (dg t⁻¹ * (wl * up (t⁻¹ : ℂˣ))) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, wl, lo, up, Matrix.mul_apply, Fin.sum_univ_two]
theorem split (A : SL2) (a : ℂˣ) (h : A.1 0 0 = a) : A = lo (A.1 1 0 / a) * (dg a * up (A.1 0 1 / a)) := by
  have d := A.2
  rw [Matrix.det_fin_two, h] at d
  have a0 := a.ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, lo, up, Matrix.mul_apply, Fin.sum_univ_two, h] <;> field_simp
  linear_combination d

variable (σ : SL2 →* Module.End ℂ V)

/-- Matrix elements are polynomials in the entries. -/
def Poly : Prop := ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ,
  ∀ A : SL2, ℓ (σ A v) = p.eval fun i => A.1 i.1 i.2
/-- `v` has weight `k`. -/
def Wt (k : ℤ) (v : V) : Prop := ∀ z : ℂˣ, σ (dg z) v = ((z ^ k : ℂˣ) : ℂ) • v

variable {σ} {W : Submodule ℂ V} [FiniteDimensional ℂ W]

theorem laurent (P : Poly σ) (hW : ∀ A, ∀ v ∈ W, σ A v ∈ W) {v : V} (hv : v ∈ W) (A B : SL2) :
    ∃ (s : Finset ℤ) (X : ℤ → V), (∀ k, X k ∈ W) ∧ ∀ z : ℂˣ, σ (A * dg z * B) v = ∑ k ∈ s, ((z ^ k : ℂˣ) : ℂ) • X k := by
  have key := vec_expand (W := W) (F := fun z : ℂˣ => σ (A * dg z * B) v) (fun z => hW _ _ hv)
    (fun (k : ℤ) (z : ℂˣ) => ((z ^ k : ℂˣ) : ℂ))
  beta_reduce at key
  refine key fun ℓ => ?_
  clear key
  obtain ⟨p, hp⟩ := P v ℓ
  simp only [hp]
  have sp := poly_span (fun (k : ℤ) (z : ℂˣ) => ((z ^ k : ℂˣ) : ℂ)) (by funext z; simp)
    (fun a b => by funext z; simp [_root_.zpow_add]) (fun (i : Fin 2 × Fin 2) (z : ℂˣ) => (A * dg z * B).1 i.1 i.2)
  refine sp (fun i => ?_) p
  clear sp
  have a1 : (fun z : ℂˣ => (z : ℂ)) ∈ Submodule.span ℂ (Set.range fun (k : ℤ) (z : ℂˣ) => ((z ^ k : ℂˣ) : ℂ)) :=
    Submodule.subset_span ⟨1, by simp⟩
  have a2 : (fun z : ℂˣ => ((z⁻¹ : ℂˣ) : ℂ)) ∈ Submodule.span ℂ (Set.range fun (k : ℤ) (z : ℂˣ) => ((z ^ k : ℂˣ) : ℂ)) :=
    Submodule.subset_span ⟨-1, by simp⟩
  convert Submodule.add_mem _ (Submodule.smul_mem _ (A.1 i.1 0 * B.1 0 i.2) a1)
    (Submodule.smul_mem _ (A.1 i.1 1 * B.1 1 i.2) a2) using 1
  funext z
  simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Expansion along a one-parameter group `t ↦ 1 + t N`. -/
theorem taylor (P : Poly σ) (hW : ∀ A, ∀ v ∈ W, σ A v ∈ W) {v : V} (hv : v ∈ W) (u : ℂ → SL2) (a b : M2)
    (hu : ∀ t, (u t).1 = a + t • b) :
    ∃ (s : Finset ℕ) (X : ℕ → V), (∀ k, X k ∈ W) ∧ ∀ t, σ (u t) v = ∑ k ∈ s, t ^ k • X k := by
  have key := vec_expand (W := W) (F := fun t : ℂ => σ (u t) v) (fun z => hW _ _ hv) (fun (k : ℕ) (t : ℂ) => t ^ k)
  beta_reduce at key
  refine key fun ℓ => ?_
  clear key
  obtain ⟨p, hp⟩ := P v ℓ
  simp only [hp]
  have sp := poly_span (fun (k : ℕ) (t : ℂ) => t ^ k) (by funext z; simp)
    (fun a b => by funext z; simp [pow_add]) (fun (i : Fin 2 × Fin 2) (t : ℂ) => (u t).1 i.1 i.2)
  refine sp (fun i => ?_) p
  clear sp
  have a0 : (fun t : ℂ => t ^ 0) ∈ Submodule.span ℂ (Set.range fun (k : ℕ) (t : ℂ) => t ^ k) := Submodule.subset_span ⟨0, rfl⟩
  have a1 : (fun t : ℂ => t ^ 1) ∈ Submodule.span ℂ (Set.range fun (k : ℕ) (t : ℂ) => t ^ k) := Submodule.subset_span ⟨1, rfl⟩
  convert Submodule.add_mem _ (Submodule.smul_mem _ (a i.1 i.2) a0) (Submodule.smul_mem _ (b i.1 i.2) a1) using 1
  funext z
  simp [hu, mul_comm]

theorem pow_eq_zpow (s : Finset ℕ) (Y : ℕ → V) (z : ℂˣ) :
    ∑ k ∈ s, (z : ℂ) ^ k • Y k = ∑ k ∈ s.map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩, ((z ^ k : ℂˣ) : ℂ) • Y k.toNat := by
  rw [Finset.sum_map]; simp

theorem pow_zero' {s : Finset ℕ} {Y : ℕ → V} (h : ∀ z : ℂˣ, ∑ k ∈ s, (z : ℂ) ^ k • Y k = 0) : ∀ k ∈ s, Y k = 0 := by
  intro k hk
  have := zpow_zero (Y := fun k : ℤ => Y k.toNat) (fun z => (pow_eq_zpow s Y z).symm.trans (h z)) k
    (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
  simpa using this

theorem exists_weight (P : Poly σ) (hW : ∀ A, ∀ v ∈ W, σ A v ∈ W) {v : V} (hv : v ∈ W) (h0 : v ≠ 0) :
    ∃ k, ∃ w ∈ W, w ≠ 0 ∧ Wt σ k w := by
  obtain ⟨s, X, hX, e⟩ := laurent P hW hv 1 1
  simp only [one_mul, mul_one] at e
  have wt : ∀ k ∈ s, Wt σ k (X k) := fun k hk y => by
    rw [← sub_eq_zero]
    refine zpow_zero (s := s) (Y := fun k => σ (dg y) (X k) - ((y ^ k : ℂˣ) : ℂ) • X k) (fun z => ?_) k hk
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    have a := e (y * z)
    rw [dg_mul, map_mul, Module.End.mul_apply, e z, map_sum] at a
    simp only [map_smul] at a
    rw [a]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_zpow, Units.val_mul, mul_comm]
  by_contra hn
  push_neg at hn
  apply h0
  have a := e 1
  rw [dg_one, map_one, Module.End.one_apply] at a
  rw [a]
  refine Finset.sum_eq_zero fun k hk => ?_
  have : X k = 0 := by_contra fun h => hn k (X k) (hX k) h (wt k hk)
  simp [this]

theorem finite_weights (W : Submodule ℂ V) [FiniteDimensional ℂ W] : {k | ∃ w ∈ W, w ≠ 0 ∧ Wt σ k w}.Finite := by
  let S := {k | ∃ w ∈ W, w ≠ 0 ∧ Wt σ k w}
  choose w hw h0 ht using fun k : S => k.2
  have li : LinearIndependent ℂ w := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    classical
    have := zpow_zero (s := s.map ⟨Subtype.val, Subtype.val_injective⟩)
      (Y := fun k => if h : k ∈ S then g ⟨k, h⟩ • w ⟨k, h⟩ else 0) (fun z => ?_) i (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    · simp only [i.2, dite_true] at this
      exact (smul_eq_zero.mp this).resolve_right (h0 i)
    · rw [Finset.sum_map]
      have a := congrArg (σ (dg z)) hg
      rw [map_sum, map_zero] at a
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) a
      have kS : (k : ℤ) ∈ S := k.2
      simp only [Function.Embedding.coeFn_mk, kS, dite_true, map_smul, ht k z]
      exact smul_comm _ _ _
  have li' : LinearIndependent ℂ (fun k : S => (⟨w k, hw k⟩ : W)) := by
    apply LinearIndependent.of_comp W.subtype; exact li
  exact Set.finite_coe_iff.mp li'.finite

end GoT.WardLib.Sl2
