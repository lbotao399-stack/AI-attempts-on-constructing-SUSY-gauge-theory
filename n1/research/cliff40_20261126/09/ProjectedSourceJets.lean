import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Finite algebra for the moving joint source-site projection graph.
The physical cutoff/germ, Haar action, source radii, component graph and
integrability are separate analytic suppliers. This code treats finite
ordered jets and does not assert an all-order analytic aperture. -/
namespace ProjectedSourceJets
open scoped BigOperators

section Jet
variable {α : Type*} [Fintype α] [DecidableEq α]

def subsetConv (a b : Finset α → ℂ) (S : Finset α) : ℂ :=
  ∑ T ∈ S.powerset, a T * b (S \ T)

noncomputable def jetNorm (θ : ℝ) (a : Finset α → ℂ) : ℝ :=
  ∑ S : Finset α, θ^S.card * ‖a S‖

def disjointPairs : Finset (Finset α × Finset α) :=
  Finset.univ.filter (fun p => Disjoint p.1 p.2)

/-- Subset Leibniz convolution is exactly a disjoint pair sum with fixed
union. This identifies the coefficient indices rather than comparing
signed generating-series values. -/
theorem subsetConv_pair (a b : Finset α → ℂ) (S : Finset α) :
    subsetConv a b S =
      ∑ p ∈ disjointPairs.filter (fun p => p.1 ∪ p.2 = S), a p.1 * b p.2 := by
  unfold subsetConv
  apply Finset.sum_bij (fun T _ => (T,S \ T))
  · intro T ht
    simp only [disjointPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp ht)⟩
  · intro T _ V _ h
    exact congrArg Prod.fst h
  · intro p hp
    have h := Finset.mem_filter.mp hp
    have hd : Disjoint p.1 p.2 := (Finset.mem_filter.mp h.1).2
    refine ⟨p.1, Finset.mem_powerset.mpr ?_, ?_⟩
    · rw [← h.2]; exact Finset.subset_union_left
    · apply Prod.ext
      · rfl
      · change S \ p.1 = p.2
        rw [← h.2, Finset.union_sdiff_cancel_left hd]
  · intro _ _
    rfl

/-- Weighted squarefree derivative coefficient norm is submultiplicative. -/
theorem jetNorm_mul (θ : ℝ) (hθ : 0 ≤ θ) (a b : Finset α → ℂ) :
    jetNorm θ (subsetConv a b) ≤ jetNorm θ a * jetNorm θ b := by
  let P : Finset (Finset α × Finset α) := disjointPairs
  let g : Finset α × Finset α → Finset α := fun p => p.1 ∪ p.2
  let W : Finset α × Finset α → ℝ :=
    fun p => (θ^p.1.card * ‖a p.1‖)*(θ^p.2.card * ‖b p.2‖)
  have hW : ∀ p, 0 ≤ W p := fun _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hθ _) (norm_nonneg _))
      (mul_nonneg (pow_nonneg hθ _) (norm_nonneg _))
  unfold jetNorm
  calc
    _ ≤ ∑ S : Finset α, ∑ p ∈ P.filter (fun p => g p = S), W p := by
      apply Finset.sum_le_sum
      intro S _
      rw [subsetConv_pair]
      calc
        _ ≤ θ^S.card * ∑ p ∈ P.filter (fun p => g p = S), ‖a p.1 * b p.2‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hθ _)
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          have h := Finset.mem_filter.mp hp
          have hd : Disjoint p.1 p.2 := (Finset.mem_filter.mp h.1).2
          have hu : p.1 ∪ p.2 = S := h.2
          rw [← hu, Finset.card_union_of_disjoint hd, pow_add, Complex.norm_mul]
          unfold W
          ring
    _ = ∑ p ∈ P, W p := Finset.sum_fiberwise P g W
    _ ≤ ∑ p : Finset α × Finset α, W p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hW p)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold W
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

omit [DecidableEq α] in
/-- Coefficientwise joint averaging does not exceed the average jet price.
This is not independent multiplication of projected factors. -/
theorem averaged_jetNorm {ι : Type*} [Fintype ι]
    (θ : ℝ) (hθ : 0 ≤ θ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : ι → Finset α → ℂ) :
    jetNorm θ (fun S => ∑ i, (w i : ℂ)*a i S) ≤
      ∑ i, w i * jetNorm θ (a i) := by
  unfold jetNorm
  calc
    _ ≤ ∑ S : Finset α, θ^S.card * ∑ i, w i * ‖a i S‖ := by
      apply Finset.sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hθ _)
      simpa [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg, hw] using
        norm_sum_le Finset.univ (fun i => (w i : ℂ) * a i S)
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro S _
      ring

theorem joint_reference_deviation_price {ι : Type*} [Fintype ι]
    (θ : ℝ) (hθ : 0 ≤ θ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1)
    (a b : ι → Finset α → ℂ) (A B : ℝ) (hA : 0 ≤ A)
    (ha : ∀ i, jetNorm θ (a i) ≤ A)
    (hb : ∀ i, jetNorm θ (b i) ≤ B) :
    jetNorm θ (fun S => ∑ i, (w i : ℂ) * subsetConv (a i) (b i) S) ≤ A*B := by
  have hbn : ∀ i, 0 ≤ jetNorm θ (b i) := fun i =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hθ _) (norm_nonneg _)
  calc
    _ ≤ ∑ i, w i * jetNorm θ (subsetConv (a i) (b i)) :=
      averaged_jetNorm θ hθ w hw _
    _ ≤ ∑ i, w i * (A*B) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      exact (jetNorm_mul θ hθ (a i) (b i)).trans
        (mul_le_mul (ha i) (hb i) (hbn i) hA)
    _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]

#print axioms subsetConv_pair
#print axioms jetNorm_mul
#print axioms averaged_jetNorm
#print axioms joint_reference_deviation_price
end Jet

/-- Finite-order derivative overhead can be made arbitrarily small.
A safe factor j 2^j is enough at fixed order. No all-order claim. -/
theorem finite_jet_slack (j : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1+θ)^j-1 ≤ (j:ℝ)*2^j*θ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : (1+θ)^j ≤ (2:ℝ)^j :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hj : 0 ≤ (j:ℝ) := by positivity
    rw [pow_succ, pow_succ, Nat.cast_succ]
    calc
      _ = ((1+θ)^j-1)+θ*(1+θ)^j := by ring
      _ ≤ (j:ℝ)*2^j*θ+θ*2^j :=
        add_le_add ih (mul_le_mul_of_nonneg_left hpow h0)
      _ ≤ _ := by
        have hh : 0 ≤ (j+1:ℝ)*2^j*θ := by positivity
        linarith [show (j:ℝ)*2^j*θ+θ*2^j = (j+1:ℝ)*2^j*θ by ring,
          show (j+1:ℝ)*(2^j*2)*θ = 2*((j+1:ℝ)*2^j*θ) by ring]

/-- Physical degree at least d pays a ρ^d shrinking factor. -/
theorem source_degree_shrink {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (degree : ι → ℕ) (ρ : ℝ) (d : ℕ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ha : ∀ i, 0 ≤ a i)
    (hd : ∀ i ∈ S, d ≤ degree i) :
    (∑ i ∈ S, ρ^(degree i)*a i) ≤ ρ^d * ∑ i ∈ S, a i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ1 (hd i hi)) (ha i)

/-- Joint extraction from independent physical-degree, deviation-grade,
and ordered-jet weights. -/
theorem three_weight_extract {ι : Type*} (S T : Finset ι) (hTS : T ⊆ S)
    (a : ι → ℝ) (d n j : ι → ℕ) (ρ R θ C : ℝ) (d0 n0 j0 : ℕ)
    (hρ : 0 < ρ) (hR : 1 ≤ R) (hθ : 0 < θ) (ha : ∀ i, 0 ≤ a i)
    (hd : ∀ i ∈ T, d i = d0) (hn : ∀ i ∈ T, n0 ≤ n i)
    (hj : ∀ i ∈ T, j i = j0)
    (hC : (∑ i ∈ S, a i * (ρ^(d i)*R^(n i)*θ^(j i))) ≤ C) :
    (∑ i ∈ T, a i) ≤ C/(ρ^d0*R^n0*θ^j0) := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hden : 0 < ρ^d0*R^n0*θ^j0 := by positivity
  apply (le_div_iff₀ hden).2
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ T, a i * (ρ^(d i)*R^(n i)*θ^(j i)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hd i hi, hj i hi]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (hn i hi)) (pow_nonneg hρ.le _))
          (pow_nonneg hθ.le _)) (ha i)
    _ ≤ ∑ i ∈ S, a i * (ρ^(d i)*R^(n i)*θ^(j i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hTS
      intro i _ _
      exact mul_nonneg (ha i) (mul_nonneg (mul_nonneg (pow_nonneg hρ.le _) (pow_nonneg hRp.le _)) (pow_nonneg hθ.le _))
    _ ≤ C := hC

/-- Two separate reserves: first-stage component site counts and the
second-stage union BOTH paid from the joint enlarged generator radius. -/
theorem independent_site_reserves {ι κ σ : Type*} [DecidableEq σ]
    (I : Finset ι) (J : ι → Finset κ) (S : κ → Finset σ)
    (degree : κ → ℕ) (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hS : ∀ a, (S a).card ≤ degree a) :
    Real.exp (δ * (↑(∑ i ∈ I, ((J i).biUnion S).card) : ℝ)) *
      Real.exp (ε * (↑(I.biUnion (fun i => (J i).biUnion S)).card : ℝ)) ≤
        Real.exp ((δ+ε) * (↑(∑ i ∈ I, ∑ a ∈ J i, degree a) : ℝ)) := by
  have h1n : (∑ i ∈ I, ((J i).biUnion S).card) ≤
      ∑ i ∈ I, ∑ a ∈ J i, degree a := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => hS _)
  have h2n : (I.biUnion (fun i => (J i).biUnion S)).card ≤
      ∑ i ∈ I, ∑ a ∈ J i, degree a := Finset.card_biUnion_le.trans h1n
  have h1 : (↑(∑ i ∈ I, ((J i).biUnion S).card) : ℝ) ≤
      (↑(∑ i ∈ I, ∑ a ∈ J i, degree a) : ℝ) := by exact_mod_cast h1n
  have h2 : (↑(I.biUnion (fun i => (J i).biUnion S)).card : ℝ) ≤
      (↑(∑ i ∈ I, ∑ a ∈ J i, degree a) : ℝ) := by exact_mod_cast h2n
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ δ * (↑(∑ i ∈ I, ∑ a ∈ J i, degree a) : ℝ) +
        ε * (↑(∑ i ∈ I, ∑ a ∈ J i, degree a) : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hδ) (mul_le_mul_of_nonneg_left h2 hε)
    _ = _ := by ring

/-- A block-preserving projection cannot introduce a different
site-degree block; the grade can include the full site footprint. -/
theorem projected_grade_preserved {ι κ γ : Type*} [Fintype ι]
    (P : ι → κ → ℂ) (a : ι → ℂ) (g : ι → γ) (h : κ → γ) (z : γ)
    (hP : ∀ i j, g i ≠ h j → P i j = 0)
    (ha : ∀ i, g i ≠ z → a i = 0) (j : κ) (hj : h j ≠ z) :
    (∑ i, P i j * a i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hg : g i = z
  · rw [hP i j (by rw [hg]; exact Ne.symm hj), zero_mul]
  · rw [ha i hg, mul_zero]

/-- Fixed projection commutes with extracting linear jet coefficients. -/
theorem projection_jet_interchange {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : κ → ℂ) (w : ι → ℂ) (a : ι → κ → ℂ) :
    (∑ k, P k * ∑ i, w i * a i k) =
      ∑ i, w i * ∑ k, P k * a i k := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Subtract AFTER the same joint projection; no factorization of it. -/
theorem joint_product_subtraction {ι A : Type*} [CommRing A]
    (S : Finset ι) (w ref dev : ι → A) :
    (∑ i ∈ S, w i * (ref i * (1+dev i))) -
      (∑ i ∈ S, w i * ref i) = ∑ i ∈ S, w i * (ref i * dev i) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Grade zero evaluation is a ring hom, e.g. at u=0 of a formal series.
No other factorization of the joint projection is inferred. -/
theorem grade_zero_joint_product {ι A B : Type*} [CommRing A] [CommRing B]
    (ev : A →+* B) (S : Finset ι) (w ref dev : ι → A)
    (hdev : ∀ i ∈ S, ev (dev i) = 1) :
    ev ((∑ i ∈ S, w i * (ref i * dev i)) - (∑ i ∈ S, w i * ref i)) = 0 := by
  simp only [map_sub, map_sum, map_mul]
  have h : (∑ i ∈ S, ev (w i) * (ev (ref i) * ev (dev i))) =
      ∑ i ∈ S, ev (w i) * ev (ref i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hdev i hi, mul_one]
  rw [h, sub_self]

/-- Formal nilpotent logarithm is a finite polynomial in P−1. Equality
under grade zero evaluation forces its grade-zero cancellation. -/
theorem grade_zero_log_cancel {A B : Type*} [CommRing A] [CommRing B]
    (ev : A →+* B) (P R : A) (S : Finset ℕ) (c : ℕ → A)
    (h : ev P = ev R) :
    ev ((∑ k ∈ S, c k * (P-1)^k) - (∑ k ∈ S, c k * (R-1)^k)) = 0 := by
  simp only [map_sub, map_sum, map_mul, map_pow, map_one, h, sub_self]

/-- A strict value receipt admits a positive finite-order jet radius;
the extra overhead is deliberately bounded by a safe factor j 2^j. -/
theorem positive_slack_choice (j : ℕ) (v p C : ℝ) (hp : 0 ≤ p)
    (hstrict : v < C) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ v + p*((1+θ)^j-1) < C := by
  let D : ℝ := p*(j:ℝ)*2^j
  have hD : 0 ≤ D := by unfold D; positivity
  have hgap : 0 < C-v := by linarith
  have hpos : 0 < 2*(D+1) := by linarith
  let θ : ℝ := min 1 ((C-v)/(2*(D+1)))
  have hθ : 0 < θ := lt_min zero_lt_one (div_pos hgap hpos)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ2 : θ ≤ (C-v)/(2*(D+1)) := min_le_right _ _
  have hθprod : θ*(2*(D+1)) ≤ C-v := (le_div_iff₀ hpos).1 hθ2
  refine ⟨θ,hθ,hθ1,?_⟩
  have hprice := mul_le_mul_of_nonneg_left (finite_jet_slack j θ hθ.le hθ1) hp
  have hb : p*((j:ℝ)*2^j*θ) = D*θ := by unfold D; ring
  rw [hb] at hprice
  have hnonneg : 0 ≤ D*θ := mul_nonneg hD hθ.le
  nlinarith [hθprod]

/-- Finite nilpotent inverse, proved by telescoping instead of analytic
Neumann convergence. The cutoff includes orders zero through d. -/
theorem finite_inverse_formula {A : Type*} [CommRing A] (n : A) (k : ℕ) :
    (1+n)*(∑ i ∈ Finset.range k, (-n)^i) = 1-(-n)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

theorem nilpotent_inverse {A : Type*} [CommRing A] (n : A) (d : ℕ)
    (h : n^(d+1) = 0) :
    (1+n)*(∑ i ∈ Finset.range (d+1), (-n)^i) = 1 := by
  rw [finite_inverse_formula, neg_pow, h, mul_zero, sub_zero]

/-- Local dressing T(X)=W^-1 P(E X), W=P(E), is unital. There is no
claim that T multiplies arbitrary projected factors. -/
theorem dressed_reference_unit {A : Type*} [CommRing A] (P : A → A) (E : A)
    (d : ℕ) (h : (P E-1)^(d+1)=0) :
    (∑ i ∈ Finset.range (d+1), (-(P E-1))^i) * P (E*1) = 1 := by
  rw [mul_one, mul_comm]
  have hinv := nilpotent_inverse (P E-1) d h
  have hE : 1+(P E-1) = P E := by ring
  rwa [hE] at hinv

/-- In twelve site-local source generators seven disjoint monomials
of local degree at least two cannot coexist. This is the counting
ingredient for the d=6 nilpotent local inverse (once its lower local
degree is independently established). -/
theorem seven_site_terms_impossible (S : Fin 7 → Finset (Fin 12))
    (hdisj : (↑(Finset.univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint S)
    (hdeg : ∀ i, 2 ≤ (S i).card) : False := by
  have hsum : (∑ i : Fin 7, 2) ≤ ∑ i : Fin 7, (S i).card :=
    Finset.sum_le_sum fun i _ => hdeg i
  have hsub : (Finset.univ.biUnion S).card ≤ Fintype.card (Fin 12) :=
    Finset.card_le_univ _
  have hcard : (Finset.univ.biUnion S).card = ∑ i, (S i).card :=
    Finset.card_biUnion hdisj
  rw [hcard] at hsub
  norm_num at hsum hsub
  omega

#print axioms positive_slack_choice
#print axioms finite_inverse_formula
#print axioms nilpotent_inverse
#print axioms dressed_reference_unit
#print axioms seven_site_terms_impossible

#print axioms finite_jet_slack
#print axioms source_degree_shrink
#print axioms three_weight_extract
#print axioms independent_site_reserves
#print axioms projected_grade_preserved
#print axioms projection_jet_interchange
#print axioms joint_product_subtraction
#print axioms grade_zero_joint_product
#print axioms grade_zero_log_cancel
/-- Commutator identity with a true two-sided inverse. Associativity is
enough; neither P nor the operator S is assumed commutative. -/
theorem inverse_commutator {R : Type*} [Ring R] (S I P : R)
    (hL : I*S = 1) (hR : S*I = 1) :
    S*P-P*S = -(S*(I*P-P*I)*S) := by
  calc
    _ = -(1*P*S-S*P*1) := by simp
    _ = -((S*I)*P*S-S*P*(I*S)) := by rw [hL,hR]
    _ = _ := by noncomm_ring

/-- Sharp scalar lower cost for a first positive site reserve δ
charged on a two-occupied-site edge: exp(2δ)/δ has minimum 2e at δ=1/2.
The second independent reserve is not used here. -/
theorem twice_reserve_cost_lower (δ : ℝ) (hδ : 0 < δ) :
    2*Real.exp 1 ≤ Real.exp (2*δ)/δ := by
  have h : 2*δ ≤ Real.exp (2*δ-1) := by
    linarith [Real.add_one_le_exp (2*δ-1)]
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le
  rw [← Real.exp_add] at hmul
  have harg : 2*δ-1+1=2*δ := by ring
  rw [harg] at hmul
  apply (le_div_iff₀ hδ).2
  calc
    _ = (2*δ)*Real.exp 1 := by ring
    _ ≤ _ := hmul

/-- Lower bound inherited from an upper commutator sandwich estimate;
positivity is required only for the dividing operator price. -/
theorem sandwich_lower (a s b : ℝ) (hs : 0 < s) (h : a ≤ s^2*b) :
    a/s^2 ≤ b := by
  apply (div_le_iff₀ (pow_pos hs 2)).2
  simpa [mul_comm] using h

#print axioms inverse_commutator
#print axioms twice_reserve_cost_lower
#print axioms sandwich_lower

end ProjectedSourceJets
