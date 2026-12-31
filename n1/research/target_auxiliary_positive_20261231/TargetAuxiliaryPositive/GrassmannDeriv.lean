import Paper.Grassmann

/-!
# Grassmann interior derivation and uniqueness of Gaussian Berezin functionals

For any finite index type `n`:
1. `grassParity : Grass n →ₐ[ℂ] Grass n` is the grading involution `gen p ↦ -gen p`.
2. `grassDeriv (p : n) : Grass n →ₗ[ℂ] Grass n` is the graded left derivation
   `grassDeriv p (gen q) = δ_{p q}` satisfying
   `grassDeriv p (x * y) = grassParity x * grassDeriv p y + grassDeriv p x * y`.
3. `gaussianOn (-M) * gaussianOn M = 1`.
4. **Uniqueness theorem (`gaussian_berezin_unique`)**:
   If `Mᵀ = -M` and a `ℂ`-linear functional `Φ : Grass n →ₗ[ℂ] ℂ` satisfies the
   first-order Schwinger–Dyson equation
   `∀ p x, Φ (grassDeriv p x + (∑ q, M p q • gen q) * x) = 0`,
   then `Φ x = Φ (topForm n) * berezinOn (gaussianOn M * x)` for all `x : Grass n`.
   No invertibility of `M` and no Pfaffian expansion are required.
-/

namespace TargetAuxiliaryPositive
open Matrix Paper
open scoped BigOperators

noncomputable section

variable {n : Type*}

/-! ## 1. Grading involution and graded left derivation via 2×2 upper-triangular lift -/

/-- The Grassmann parity involution `gen p ↦ -gen p`. -/
def grassParity : Grass n →ₐ[ℂ] Grass n :=
  ExteriorAlgebra.map (-LinearMap.id)

@[simp] theorem grassParity_gen [DecidableEq n] (p : n) : grassParity (gen p) = -gen p := by
  unfold grassParity gen
  rw [ExteriorAlgebra.map_apply_ι]
  simp

theorem grassParity_ι (v : n → ℂ) :
    grassParity (ExteriorAlgebra.ι ℂ v) = -ExteriorAlgebra.ι ℂ v := by
  unfold grassParity
  rw [ExteriorAlgebra.map_apply_ι]
  simp

theorem grassParity_form [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    grassParity (form M) = form M := by
  unfold form
  simp only [map_smul, map_sum, map_mul, grassParity_gen, neg_mul_neg]

theorem grassParity_gaussianOn [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    grassParity (gaussianOn M) = gaussianOn M := by
  unfold gaussianOn
  simp only [map_sum, map_smul, map_pow, grassParity_form]

/-- 2×2 upper-triangular matrix encoding `(grassParity x, grassDeriv p x; 0, x)`. -/
def derivLift (p : n) : Grass n →ₐ[ℂ] Matrix (Fin 2) (Fin 2) (Grass n) :=
  ExteriorAlgebra.lift ℂ
    ⟨{ toFun := fun v => !![-ExteriorAlgebra.ι ℂ v, algebraMap ℂ (Grass n) (v p);
                            0, ExteriorAlgebra.ι ℂ v]
       map_add' := fun u v => by
         ext i j
         fin_cases i <;> fin_cases j <;> simp [map_add, neg_add_rev, add_comm]
       map_smul' := fun c v => by
         ext i j
         fin_cases i <;> fin_cases j <;>
           simp [map_smul, Algebra.algebraMap_eq_smul_one, smul_smul] },
     fun v => by
       ext i j
       have hsq : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ v = 0 :=
         ExteriorAlgebra.ι_sq_zero v
       have hcomm : ExteriorAlgebra.ι ℂ v * algebraMap ℂ (Grass n) (v p) =
           algebraMap ℂ (Grass n) (v p) * ExteriorAlgebra.ι ℂ v :=
         (Algebra.commutes (v p) (ExteriorAlgebra.ι ℂ v)).symm
       fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, hsq, hcomm]⟩

/-- The graded left interior derivation `∂ / ∂θ_p` on `Grass n`. -/
def grassDeriv (p : n) : Grass n →ₗ[ℂ] Grass n where
  toFun x := derivLift p x 0 1
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

private lemma derivLift_diag (p : n) (x : Grass n) :
    derivLift p x 0 0 = grassParity x ∧
    derivLift p x 1 0 = 0 ∧
    derivLift p x 1 1 = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
  | ι v =>
    simp [derivLift, grassParity_ι]
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2,
      mul_zero, zero_mul, add_zero, zero_add, and_self]
  | add a b ha hb =>
    rw [map_add, map_add]
    simp only [Matrix.add_apply, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, add_zero, and_self]

theorem grassDeriv_one (p : n) : grassDeriv p (1 : Grass n) = 0 := by
  change derivLift p 1 0 1 = 0
  simp [map_one]

theorem grassDeriv_algebraMap (p : n) (c : ℂ) :
    grassDeriv p (algebraMap ℂ (Grass n) c) = 0 := by
  change derivLift p (algebraMap ℂ (Grass n) c) 0 1 = 0
  simp [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]

theorem grassDeriv_ι (p : n) (v : n → ℂ) :
    grassDeriv p (ExteriorAlgebra.ι ℂ v) = algebraMap ℂ (Grass n) (v p) := by
  change derivLift p (ExteriorAlgebra.ι ℂ v) 0 1 = _
  simp [derivLift]

theorem grassDeriv_gen [DecidableEq n] (p q : n) :
    grassDeriv p (gen q) = if q = p then 1 else 0 := by
  unfold gen
  rw [grassDeriv_ι, Pi.single_apply]
  by_cases h : q = p
  · subst h; simp
  · simp [h, Ne.symm h]

theorem grassDeriv_mul (p : n) (x y : Grass n) :
    grassDeriv p (x * y) = grassParity x * grassDeriv p y + grassDeriv p x * y := by
  change derivLift p (x * y) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hx := derivLift_diag p x
  have hy := derivLift_diag p y
  rw [hx.1, hy.2.2]
  rfl

theorem gen_anticomm [DecidableEq n] (p q : n) : gen p * gen q = -(gen q * gen p) := by
  have h : (gen p + gen q) * (gen p + gen q) = 0 := by
    unfold gen
    rw [← map_add]
    exact ExteriorAlgebra.ι_sq_zero _
  have hp : gen p * gen p = 0 := ExteriorAlgebra.ι_sq_zero _
  have hq : gen q * gen q = 0 := ExteriorAlgebra.ι_sq_zero _
  have hsum : gen p * gen q + gen q * gen p = 0 := by
    calc
      gen p * gen q + gen q * gen p
          = (gen p + gen q) * (gen p + gen q) - gen p * gen p - gen q * gen q := by
            noncomm_ring
      _ = 0 := by rw [h, hp, hq]; simp
  exact eq_neg_of_add_eq_zero_left hsum

variable [Fintype n] [DecidableEq n]

theorem form_comm (M : Matrix n n ℂ) (x : Grass n) : form M * x = x * form M := by
  have hgen : ∀ (a b : n) (q : n), (gen a * gen b) * gen q = gen q * (gen a * gen b) := by
    intro a b q
    calc
      gen a * gen b * gen q = gen a * (gen b * gen q) := mul_assoc _ _ _
      _ = gen a * (-(gen q * gen b)) := by rw [gen_anticomm b q]
      _ = -(gen a * gen q) * gen b := by noncomm_ring
      _ = -(-(gen q * gen a)) * gen b := by rw [gen_anticomm a q]
      _ = gen q * (gen a * gen b) := by noncomm_ring
  have hform_gen : ∀ q : n, form M * gen q = gen q * form M := by
    intro q
    unfold form
    simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [hgen a b q]
  have hform_ι : ∀ v : n → ℂ, form M * ExteriorAlgebra.ι ℂ v = ExteriorAlgebra.ι ℂ v * form M := by
    intro v
    have hv : v = ∑ q, v q • (Pi.single q 1 : n → ℂ) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    apply Finset.sum_congr rfl; intro q _
    congr 1
    exact hform_gen q
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r (form M)).symm
  | ι v => exact hform_ι v
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

theorem grassDeriv_form (M : Matrix n n ℂ) (hM : Mᵀ = -M) (p : n) :
    grassDeriv p (form M) = ∑ q, M p q • gen q := by
  unfold form
  rw [map_smul, map_sum]
  simp only [map_sum, map_smul, grassDeriv_mul, grassParity_gen, grassDeriv_gen]
  have h1 : (∑ a : n, ∑ b : n, M a b •
      (-gen a * (if b = p then (1 : Grass n) else 0) +
       (if a = p then (1 : Grass n) else 0) * gen b)) =
      (∑ a : n, M a p • (-gen a)) + ∑ b : n, M p b • gen b := by
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single p]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · rw [Finset.sum_eq_single p]
      · apply Finset.sum_congr rfl; intro b _; simp
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _; simp [ha]
      · simp
  rw [h1]
  have h2 : (∑ a : n, M a p • (-gen a)) = ∑ q : n, M p q • gen q := by
    apply Finset.sum_congr rfl; intro q _
    have hqp : M q p = -M p q := by
      have := congrFun (congrFun hM p) q
      simpa using this
    rw [hqp, neg_smul, smul_neg, neg_neg]
  rw [h2, ← two_smul ℂ, smul_smul]
  norm_num

/-! ## 2. Nilpotency, `grassDeriv_gaussianOn`, and `gaussianOn (-M) * gaussianOn M = 1` -/

lemma ιMulti_eq_zero_of_gt {k : ℕ} (hk : Fintype.card n < k) (v : Fin k → (n → ℂ)) :
    ExteriorAlgebra.ιMulti ℂ k v = 0 := by
  have expand : ∀ j, v j = ∑ q : n, v j q • (Pi.single q 1 : n → ℂ) := by
    intro j; ext q; simp [Finset.sum_apply, Pi.single_apply]
  have h : ExteriorAlgebra.ιMulti ℂ k v =
      ∑ f : Fin k → n, (∏ j, v j (f j)) • ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (f j) 1) := by
    conv_lhs => rw [show v = fun j => ∑ q : n, v j q • (Pi.single q 1 : n → ℂ) from funext expand]
    rw [show (ExteriorAlgebra.ιMulti ℂ k) (fun j => ∑ q : n, v j q • (Pi.single q 1 : n → ℂ)) =
      (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap (fun j => ∑ q : n, v j q • (Pi.single q 1 : n → ℂ)) from rfl]
    rw [MultilinearMap.map_sum_finset]
    apply Finset.sum_congr rfl; intro f _
    exact (ExteriorAlgebra.ιMulti ℂ k).map_smul_univ _ _
  rw [h]
  apply Finset.sum_eq_zero
  intro f _
  have hni : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hle
    omega
  rw [Function.not_injective_iff] at hni
  obtain ⟨i, j, hfeq, hij⟩ := hni
  rw [AlternatingMap.map_eq_zero_of_eq _ _ (by simp [hfeq]) hij, smul_zero]

lemma prod_gen_eq_zero_of_gt {k : ℕ} (hk : Fintype.card n < k) (f : Fin k → n) :
    (List.ofFn fun j => gen (f j)).prod = 0 := by
  have h := ιMulti_eq_zero_of_gt hk (fun j => Pi.single (f j) 1)
  rwa [ExteriorAlgebra.ιMulti_apply] at h

lemma prod_gen_mul_eq_zero_of_gt {k l : ℕ} (hk : Fintype.card n < k + l)
    (f : Fin k → n) (g : Fin l → n) :
    (List.ofFn fun j => gen (f j)).prod * (List.ofFn fun j => gen (g j)).prod = 0 := by
  let h : Fin (k + l) → n := Fin.append f g
  have hlist : (List.ofFn fun j => gen (f j)) ++ (List.ofFn fun j => gen (g j)) =
      List.ofFn fun j => gen (h j) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
        have heq : h ⟨i, by simp at hi2; omega⟩ = f ⟨i, hlt⟩ := by
          change Fin.append f g (Fin.castAdd l ⟨i, hlt⟩) = f ⟨i, hlt⟩
          exact Fin.append_left f g ⟨i, hlt⟩
        rw [heq]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        simp only [List.length_ofFn]
        have hge : i - k < l := by simp at hi2; omega
        have heq : h ⟨i, by simp at hi2; omega⟩ = g ⟨i - k, hge⟩ := by
          have hfin : (⟨i, by simp at hi2; omega⟩ : Fin (k + l)) = Fin.natAdd k ⟨i - k, hge⟩ := by
            ext; simp; omega
          rw [hfin]
          exact Fin.append_right f g ⟨i - k, hge⟩
        rw [heq]
  rw [← List.prod_append, hlist]
  exact prod_gen_eq_zero_of_gt hk h

private lemma form_pow_expand (M : Matrix n n ℂ) (m : ℕ) :
    ∃ (s : Finset (Fin m → n × n)) (c : (Fin m → n × n) → ℂ),
      form M ^ m =
        ∑ f ∈ s, c f • (List.ofFn fun j : Fin (2 * m) =>
          gen (if j.val % 2 = 0 then (f ⟨j.val / 2, by omega⟩).1
               else (f ⟨j.val / 2, by omega⟩).2)).prod := by
  have hform : form M = ∑ p : n × n, ((1 / 2 : ℂ) * M p.1 p.2) • (gen p.1 * gen p.2) := by
    unfold form
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [smul_smul]
  rw [hform]
  induction m with
  | zero =>
    refine ⟨{Fin.elim0}, fun _ => 1, by simp⟩
  | succ m ih =>
    obtain ⟨s, c, hpow⟩ := ih
    rw [pow_succ, hpow, Finset.sum_mul]
    let extFun : (Fin m → n × n) × (n × n) → (Fin (m + 1) → n × n) :=
      fun ⟨f, p⟩ => Fin.snoc f p
    have hinj : Function.Injective extFun := by
      intro ⟨f₁, p₁⟩ ⟨f₂, p₂⟩ he
      have hp : p₁ = p₂ := by
        have := congrFun he (Fin.last m)
        simpa [extFun] using this
      have hf : f₁ = f₂ := by
        funext i
        have := congrFun he i.castSucc
        simpa [extFun] using this
      exact Prod.ext hf hp
    refine ⟨(s ×ˢ Finset.univ).image extFun,
      fun g => c (fun i => g i.castSucc) * ((1 / 2 : ℂ) * M (g (Fin.last m)).1 (g (Fin.last m)).2), ?_⟩
    rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_product]
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [smul_mul_smul_comm]
    have hcoeff : c (fun i => extFun (f, p) i.castSucc) *
        ((1 / 2 : ℂ) * M (extFun (f, p) (Fin.last m)).1 (extFun (f, p) (Fin.last m)).2) =
        c f * ((1 / 2 : ℂ) * M p.1 p.2) := by
      simp [extFun]
    rw [← hcoeff]
    congr 1
    have hlist : (List.ofFn fun j : Fin (2 * (m + 1)) =>
        gen (if j.val % 2 = 0 then (extFun (f, p) ⟨j.val / 2, by omega⟩).1
             else (extFun (f, p) ⟨j.val / 2, by omega⟩).2)) =
        (List.ofFn fun j : Fin (2 * m) =>
          gen (if j.val % 2 = 0 then (f ⟨j.val / 2, by omega⟩).1
               else (f ⟨j.val / 2, by omega⟩).2)) ++ [gen p.1, gen p.2] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        by_cases hlt : i < 2 * m
        · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
          have hdiv : i / 2 < m := by omega
          have hcast : (⟨i / 2, by omega⟩ : Fin (m + 1)) = (⟨i / 2, hdiv⟩ : Fin m).castSucc := rfl
          simp only [extFun, hcast, Fin.snoc_castSucc]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn]
          have hi_cases : i = 2 * m ∨ i = 2 * m + 1 := by simp at hi1; omega
          rcases hi_cases with rfl | rfl
          · have hlast : (⟨2 * m / 2, by omega⟩ : Fin (m + 1)) = Fin.last m := by
              ext; simp
            have hmod : (2 * m) % 2 = 0 := by omega
            simp only [hmod, ↓reduceIte, extFun, hlast, Fin.snoc_last, Nat.sub_self,
              List.getElem_cons_zero]
          · have hlast : (⟨(2 * m + 1) / 2, by omega⟩ : Fin (m + 1)) = Fin.last m := by
              ext; simp; omega
            have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
            have hsub : 2 * m + 1 - 2 * m = 1 := by omega
            simp only [hmod, ↓reduceIte, extFun, hlast, Fin.snoc_last, hsub,
              List.getElem_cons_succ, List.getElem_cons_zero]
    rw [hlist, List.prod_append]
    simp

theorem form_pow_eq_zero (M : Matrix n n ℂ) {k : ℕ} (hk : Fintype.card n < 2 * k) :
    form M ^ k = 0 := by
  obtain ⟨s, c, heq⟩ := form_pow_expand M k
  rw [heq]
  apply Finset.sum_eq_zero
  intro f _
  rw [prod_gen_eq_zero_of_gt hk, smul_zero]

theorem form_pow_mul_top_eq_zero (M : Matrix n n ℂ) {k : ℕ} (hk : 0 < k)
    (g : Fin (Fintype.card n) → n) :
    form M ^ k * (List.ofFn fun j => gen (g j)).prod = 0 := by
  obtain ⟨s, c, heq⟩ := form_pow_expand M k
  rw [heq, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro f _
  rw [smul_mul_assoc, prod_gen_mul_eq_zero_of_gt (by omega), smul_zero]

theorem gaussianOn_neg_mul (M : Matrix n n ℂ) :
    gaussianOn (-M) * gaussianOn M = 1 := by
  have hneg : form (-M) = -form M := by
    unfold form
    simp [Finset.sum_neg_distrib]
  have hcomm : Commute (form (-M)) (form M) := form_comm (-M) (form M)
  have hsum_zero : form (-M) + form M = 0 := by rw [hneg, neg_add_cancel]
  let N := Fintype.card n
  have hnil : ∀ k, N < k → form M ^ k = 0 := fun k hk => form_pow_eq_zero M (by omega)
  have hnil_neg : ∀ k, N < k → form (-M) ^ k = 0 := fun k hk => form_pow_eq_zero (-M) (by omega)
  let term : ℕ × ℕ → Grass n := fun ij =>
    ((ij.1.factorial : ℂ)⁻¹ • form (-M) ^ ij.1) * ((ij.2.factorial : ℂ)⁻¹ • form M ^ ij.2)
  have hterm_zero : ∀ ij : ℕ × ℕ, ¬ (ij.1 < N + 1 ∧ ij.2 < N + 1) → term ij = 0 := by
    intro ⟨a, b⟩ h
    unfold term
    by_cases ha : a < N + 1
    · have hb : N < b := by omega
      rw [hnil b hb, smul_zero, mul_zero]
    · have ha' : N < a := by omega
      rw [hnil_neg a ha', smul_zero, zero_mul]
  let diag : ℕ → Finset (ℕ × ℕ) := fun k => (Finset.range (k + 1)).image (fun i => (i, k - i))
  have hprod_eq :
      (∑ i ∈ Finset.range (N + 1), (i.factorial : ℂ)⁻¹ • form (-M) ^ i) *
        (∑ j ∈ Finset.range (N + 1), (j.factorial : ℂ)⁻¹ • form M ^ j) =
      ∑ k ∈ Finset.range (2 * N + 1), ∑ i ∈ Finset.range (k + 1), term (i, k - i) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hsub : Finset.range (N + 1) ×ˢ Finset.range (N + 1) ⊆
        (Finset.range (2 * N + 1)).biUnion diag := by
      intro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      simp only [Finset.mem_biUnion, Finset.mem_range, diag, Finset.mem_image]
      refine ⟨a + b, by omega, a, by omega, ?_⟩
      ext <;> simp
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_image]
        intro a _ b _ h; exact congrArg Prod.fst h
      · intro k₁ _ k₂ _ hne
        show Disjoint (diag k₁) (diag k₂)
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [diag, Finset.mem_image, Finset.mem_range] at h1 h2
        obtain ⟨i₁, hi₁, he₁⟩ := h1
        obtain ⟨i₂, hi₂, he₂⟩ := h2
        have h1' : a = i₁ ∧ b = k₁ - i₁ := Prod.mk.inj he₁.symm
        have h2' : a = i₂ ∧ b = k₂ - i₂ := Prod.mk.inj he₂.symm
        exact hne (by omega)
    · intro ij _ hij
      apply hterm_zero
      simpa [Finset.mem_product, Finset.mem_range] using hij
  change (∑ i ∈ Finset.range (N + 1), (i.factorial : ℂ)⁻¹ • form (-M) ^ i) *
      (∑ j ∈ Finset.range (N + 1), (j.factorial : ℂ)⁻¹ • form M ^ j) = 1
  rw [hprod_eq, Finset.sum_eq_single 0]
  · simp [term]
  · intro k _ hk
    have hbin : ∑ i ∈ Finset.range (k + 1), term (i, k - i) =
        (k.factorial : ℂ)⁻¹ • (form (-M) + form M) ^ k := by
      rw [hcomm.add_pow, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      unfold term
      rw [smul_mul_smul_comm]
      have hcast : form (-M) ^ i * form M ^ (k - i) * (k.choose i : Grass n) =
          (k.choose i : ℂ) • (form (-M) ^ i * form M ^ (k - i)) := by
        rw [Algebra.smul_def, Algebra.commutes, map_natCast]
      rw [hcast, smul_smul]
      congr 1
      have hchoose : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
          (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfki : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      have hch_eq : (i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹ =
          (k.factorial : ℂ)⁻¹ * (k.choose i : ℂ) := by
        calc
          (i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹
              = (k.factorial : ℂ)⁻¹ * ((k.factorial : ℂ) *
                  ((i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hfk, one_mul]
          _ = (k.factorial : ℂ)⁻¹ * (k.choose i : ℂ) := by
                rw [← hchoose]
                field_simp [hfi, hfki]
      exact hch_eq
    rw [hbin, hsum_zero, zero_pow hk, smul_zero]
  · simp

theorem grassDeriv_gaussianOn (M : Matrix n n ℂ) (hM : Mᵀ = -M) (p : n) :
    grassDeriv p (gaussianOn M) = (∑ q, M p q • gen q) * gaussianOn M := by
  have hpow : ∀ k : ℕ, grassDeriv p (form M ^ (k + 1)) =
      ((k + 1 : ℕ) : ℂ) • ((∑ q, M p q • gen q) * form M ^ k) := by
    intro k
    induction k with
    | zero =>
      simp [grassDeriv_form M hM p]
    | succ k ih =>
      rw [pow_succ, grassDeriv_mul, map_pow, grassParity_form, ih, grassDeriv_form M hM p]
      have hcomm : form M ^ (k + 1) * (∑ q, M p q • gen q) =
          (∑ q, M p q • gen q) * form M ^ (k + 1) := by
        have h1 : Commute (form M) (∑ q, M p q • gen q) := form_comm M _
        exact h1.pow_left (k + 1)
      rw [hcomm, smul_mul_assoc, mul_assoc, ← pow_succ]
      have hcast : ((k + 1 + 1 : ℕ) : ℂ) = 1 + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, add_smul, one_smul]
  unfold gaussianOn
  rw [map_sum, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, grassDeriv_one, add_zero]
  rw [Finset.mul_sum, Finset.sum_range_succ]
  have hlast : (∑ q, M p q • gen q) *
      (((Fintype.card n).factorial : ℂ)⁻¹ • form M ^ Fintype.card n) = 0 := by
    by_cases h0 : Fintype.card n = 0
    · haveI : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
      simp
    · rw [form_pow_eq_zero M (by omega), smul_zero, mul_zero]
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, hpow k, smul_smul, mul_smul_comm]
  congr 1
  have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ k
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [hfac, mul_inv, mul_comm ((k + 1 : ℕ) : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hk1, mul_one]

/-! ## 3. Top form and uniqueness of Gaussian Berezin functionals -/

/-- The canonical top Grassmann form ordered by `Fintype.equivFin n`. -/
def topForm (n : Type*) [Fintype n] [DecidableEq n] : Grass n :=
  ExteriorAlgebra.ιMulti ℂ (Fintype.card n)
    (fun j => Pi.single ((Fintype.equivFin n).symm j) 1)

theorem berezinOn_topForm : berezinOn (topForm n) = 1 := by
  unfold berezinOn topForm
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti, dif_pos rfl]
  have h : (fun q : n => (Pi.single ((Fintype.equivFin n).symm (Fintype.equivFin n q)) (1 : ℂ) : n → ℂ)) =
      Pi.basisFun ℂ n := by
    funext q; ext r; simp [Pi.basisFun_apply, Pi.single_apply]
  change (Pi.basisFun ℂ n).det
    (fun q : n => Pi.single ((Fintype.equivFin n).symm (Fintype.equivFin n q)) 1) = 1
  rw [h, Module.Basis.det_self]

theorem gaussianOn_mul_topForm (M : Matrix n n ℂ) :
    gaussianOn M * topForm n = topForm n := by
  have htop : topForm n =
      (List.ofFn fun j : Fin (Fintype.card n) => gen ((Fintype.equivFin n).symm j)).prod := by
    unfold topForm gen
    rw [ExteriorAlgebra.ιMulti_apply]
  unfold gaussianOn
  rw [Finset.sum_mul, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [htop, smul_mul_assoc, form_pow_mul_top_eq_zero M (Nat.pos_of_ne_zero hk), smul_zero]
  · simp

omit [Fintype n] in
private lemma grassDeriv_prod_of_not_mem (p : n) (l : List n) (hp : p ∉ l) :
    grassDeriv p (l.map gen).prod = 0 := by
  induction l with
  | nil => simp [grassDeriv_one]
  | cons q l ih =>
    have hqp : q ≠ p := fun h => hp (by simp [h])
    have hpl : p ∉ l := fun h => hp (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, List.prod_cons, grassDeriv_mul, grassDeriv_gen,
      if_neg hqp, zero_mul, add_zero, ih hpl, mul_zero]

/-- A linear functional annihilating the image of all `grassDeriv p` is a scalar multiple
of `berezinOn`. -/
theorem functional_eq_smul_berezinOn (Ψ : Grass n →ₗ[ℂ] ℂ)
    (hΨ : ∀ (p : n) (x : Grass n), Ψ (grassDeriv p x) = 0) :
    ∀ x : Grass n, Ψ x = Ψ (topForm n) * berezinOn x := by
  suffices h : Ψ = Ψ (topForm n) • (berezinOn : Grass n →ₗ[ℂ] ℂ) by
    intro x
    have := congrArg (fun f => f x) h
    simpa [LinearMap.smul_apply] using this
  refine ExteriorAlgebra.lhom_ext fun k => ?_
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, smul_eq_mul]
  have expand : ∀ j, v j = ∑ q : n, v j q • (Pi.single q 1 : n → ℂ) := by
    intro j; ext q; simp [Finset.sum_apply, Pi.single_apply]
  have hι : ExteriorAlgebra.ιMulti ℂ k v =
      ∑ f : Fin k → n, (∏ j, v j (f j)) •
        ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (f j) 1) := by
    conv_lhs => rw [show v = fun j => ∑ q : n, v j q • (Pi.single q 1 : n → ℂ) from funext expand]
    rw [show (ExteriorAlgebra.ιMulti ℂ k) (fun j => ∑ q : n, v j q • (Pi.single q 1 : n → ℂ)) =
      (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap (fun j => ∑ q : n, v j q • (Pi.single q 1 : n → ℂ)) from rfl]
    rw [MultilinearMap.map_sum_finset]
    apply Finset.sum_congr rfl; intro f _
    exact (ExteriorAlgebra.ιMulti ℂ k).map_smul_univ _ _
  by_cases hk : Fintype.card n = k
  · subst hk
    rw [hι, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hinj : Function.Injective f
    · let e : Fin (Fintype.card n) ≃ n :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩)
      let σ : Equiv.Perm (Fin (Fintype.card n)) := e.trans (Fintype.equivFin n)
      have hfσ : (fun j => (Pi.single (f j) (1 : ℂ) : n → ℂ)) =
          (fun j => Pi.single ((Fintype.equivFin n).symm j) 1) ∘ σ := by
        funext j
        change Pi.single (e j) 1 = Pi.single ((Fintype.equivFin n).symm (Fintype.equivFin n (e j))) 1
        simp
      have hperm : ExteriorAlgebra.ιMulti ℂ (Fintype.card n) (fun j => Pi.single (f j) 1) =
          (Equiv.Perm.sign σ : ℤ) • topForm n := by
        rw [hfσ]
        exact (ExteriorAlgebra.ιMulti ℂ (Fintype.card n)).map_perm _ σ
      rw [hperm, map_zsmul, map_zsmul, berezinOn_topForm]
      simp [zsmul_eq_mul]
      ring
    · rw [Function.not_injective_iff] at hinj
      obtain ⟨i, j, hfeq, hij⟩ := hinj
      rw [AlternatingMap.map_eq_zero_of_eq _ _ (by simp [hfeq]) hij, map_zero, map_zero,
        mul_zero, mul_zero]
  · have hb : berezinOn (ExteriorAlgebra.ιMulti ℂ k v) = 0 := by
      unfold berezinOn
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti, dif_neg hk]
      rfl
    rw [hb, mul_zero]
    by_cases hgt : Fintype.card n < k
    · rw [ιMulti_eq_zero_of_gt hgt v, map_zero]
    · have hlt : k < Fintype.card n := by omega
      rw [hι, map_sum]
      apply Finset.sum_eq_zero
      intro f _
      rw [map_smul, smul_eq_mul]
      suffices hz : Ψ (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (f j) 1)) = 0 by
        rw [hz, mul_zero]
      have hex : ∃ p : n, p ∉ Set.range f := by
        by_contra hall
        push Not at hall
        have hsurj : Function.Surjective f := fun p => hall p
        have hle := Fintype.card_le_of_surjective f hsurj
        rw [Fintype.card_fin] at hle
        omega
      obtain ⟨p, hp⟩ := hex
      have hlist : ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (f j) 1) =
          ((List.ofFn f).map gen).prod := by
        rw [ExteriorAlgebra.ιMulti_apply, List.map_ofFn]
        rfl
      have hnotmem : p ∉ List.ofFn f := by
        rw [List.mem_ofFn]
        exact hp
      have hderiv : grassDeriv p (gen p * ((List.ofFn f).map gen).prod) =
          ((List.ofFn f).map gen).prod := by
        rw [grassDeriv_mul, grassDeriv_gen, if_pos rfl, one_mul,
          grassDeriv_prod_of_not_mem p (List.ofFn f) hnotmem, mul_zero, zero_add]
      rw [hlist, ← hderiv]
      exact hΨ p _

/-- **Uniqueness of Gaussian Berezin functionals.**
If `Mᵀ = -M` and `Φ : Grass n →ₗ[ℂ] ℂ` satisfies the first-order Schwinger–Dyson
annihilation identity, then `Φ x = Φ (topForm n) * berezinOn (gaussianOn M * x)` for all `x`. -/
theorem gaussian_berezin_unique (M : Matrix n n ℂ) (hM : Mᵀ = -M)
    (Φ : Grass n →ₗ[ℂ] ℂ)
    (hΦ : ∀ (p : n) (x : Grass n), Φ (grassDeriv p x + (∑ q, M p q • gen q) * x) = 0) :
    ∀ x : Grass n, Φ x = Φ (topForm n) * berezinOn (gaussianOn M * x) := by
  let Ψ : Grass n →ₗ[ℂ] ℂ := Φ.comp (LinearMap.mulLeft ℂ (gaussianOn (-M)))
  have hMneg : (-M)ᵀ = -(-M) := by rw [transpose_neg, hM]
  have hΨ : ∀ (p : n) (y : Grass n), Ψ (grassDeriv p y) = 0 := by
    intro p y
    change Φ (gaussianOn (-M) * grassDeriv p y) = 0
    have hderiv := grassDeriv_mul p (gaussianOn (-M)) y
    rw [grassParity_gaussianOn, grassDeriv_gaussianOn (-M) hMneg p] at hderiv
    have hneg_sum : (∑ q, (-M) p q • gen q) = -(∑ q, M p q • gen q) := by
      simp [Finset.sum_neg_distrib]
    rw [hneg_sum, neg_mul, neg_mul] at hderiv
    have heq : gaussianOn (-M) * grassDeriv p y =
        grassDeriv p (gaussianOn (-M) * y) +
          (∑ q, M p q • gen q) * (gaussianOn (-M) * y) := by
      rw [hderiv, mul_assoc]
      abel
    rw [heq]
    exact hΦ p (gaussianOn (-M) * y)
  have hΨtop : Ψ (topForm n) = Φ (topForm n) := by
    change Φ (gaussianOn (-M) * topForm n) = Φ (topForm n)
    rw [gaussianOn_mul_topForm]
  intro x
  have hx : Φ x = Ψ (gaussianOn M * x) := by
    change Φ x = Φ (gaussianOn (-M) * (gaussianOn M * x))
    rw [← mul_assoc, gaussianOn_neg_mul, one_mul]
  rw [hx, functional_eq_smul_berezinOn Ψ hΨ (gaussianOn M * x), hΨtop]

end
end TargetAuxiliaryPositive

