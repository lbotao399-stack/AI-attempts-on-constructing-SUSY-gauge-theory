import TargetReconstruction.Statements.AuxiliarySplit
import TargetAuxiliaryPositive.GrassmannDeriv
import TargetAuxiliaryPositive.MassBerezinGram
import NativeFlow432
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Clauses `(G2) MatrixFlow` and `(G3) FlowGram` of `Statements/AuxiliarySplit.lean`

Proves:
- `matrixFlow_proved : TargetReconstruction.Step05.MatrixFlow` (G2).
- `flowGram_proved : TargetReconstruction.Step05.FlowGram` (G3).
-/

namespace TargetAuxiliaryPositive
open Matrix Complex Filter TwistedVacuum Paper TargetReconstruction TargetReconstruction.Step05
open scoped BigOperators Topology ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

noncomputable section

/-! ## 1. Clause `(G2) MatrixFlow` -/

section MatrixFlowProof

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private lemma hasDerivAt_matrix_of_entries {M : ℝ → Mat κ} {M' : Mat κ} {u : ℝ}
    (h : ∀ a b, HasDerivAt (fun t => M t a b) (M' a b) u) :
    HasDerivAt M M' u := by
  have hexp : ∀ t, M t = ∑ a : κ, ∑ b : κ, M t a b • Matrix.single a b (1 : ℂ) := by
    intro t
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha
      apply Finset.sum_eq_zero; intro b _; simp [ha]
    · simp
  have hexp' : M' = ∑ a : κ, ∑ b : κ, M' a b • Matrix.single a b (1 : ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha
      apply Finset.sum_eq_zero; intro b _; simp [ha]
    · simp
  have hfun : M = fun t => ∑ a : κ, ∑ b : κ, M t a b • Matrix.single a b (1 : ℂ) :=
    funext hexp
  rw [hfun, hexp']
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  let lin : ℂ →L[ℝ] Mat κ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => z • Matrix.single a b (1 : ℂ)
        map_add' := fun x y => add_smul x y _
        map_smul' := fun r x => by simp [Complex.real_smul] }
  exact lin.hasFDerivAt.comp_hasDerivAt u (h a b)

private lemma hasDerivAt_exp_neg_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • T))
      (-(NormedSpace.exp ((-t) • T) * T)) t := by
  have h1 := hasDerivAt_exp_smul_const T (-t)
  have h2 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have h3 := HasDerivAt.scomp t h1 h2
  refine h3.congr_deriv ?_
  simp only [neg_smul, one_smul]

private lemma linear_ode_exp_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] (T : E →L[ℝ] E) (M : ℝ → E)
    (hderiv : ∀ t, HasDerivAt M (T (M t)) t) (u : ℝ) :
    M u = (exponential (u • T)) (M 0) := by
  let g : ℝ → E := fun s => (NormedSpace.exp ((-s) • T)) (M s)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 := hasDerivAt_exp_neg_clm T s
    have h2 := hderiv s
    have hclm := h1.clm_apply h2
    refine hclm.congr_deriv ?_
    change (-(NormedSpace.exp ((-s) • T) * T)) (M s) +
      (NormedSpace.exp ((-s) • T)) (T (M s)) = 0
    simp
  have hg_const : g u = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) u 0
  have hg0 : g 0 = M 0 := by simp [g]
  rw [hg0] at hg_const
  have hinv : NormedSpace.exp (u • T) * NormedSpace.exp ((-u) • T) = 1 := by
    letI : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
    have hc : Commute (u • T) ((-u) • T) := (Commute.refl T).smul_left u |>.smul_right (-u)
    rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hcomp := congrArg (fun x => (NormedSpace.exp (u • T)) x) hg_const
  change (NormedSpace.exp (u • T) * NormedSpace.exp ((-u) • T)) (M u) =
    (exponential (u • T)) (M 0) at hcomp
  rw [hinv] at hcomp
  exact hcomp

omit [Fintype κ] [DecidableEq κ] in
private lemma posSemidef_real_smul {P : Mat κ} (hP : P.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (r • P).PosSemidef := by
  have hEq : r • P = (r : ℂ) • P := by ext a b; simp [Complex.real_smul]
  rw [hEq]
  exact hP.smul (by exact_mod_cast hr)

omit [Fintype κ] [DecidableEq κ] in
private lemma posSemidef_sum {ι : Type*} (s : Finset ι) (P : ι → Mat κ)
    (h : ∀ i ∈ s, (P i).PosSemidef) : (∑ i ∈ s, P i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero (n := κ) (R := ℂ)
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fintype κ] [DecidableEq κ] in
private lemma posSemidef_of_tendsto {P : ℕ → Mat κ} {L : Mat κ}
    (hP : ∀ n, (P n).PosSemidef) (htend : Tendsto P atTop (𝓝 L)) :
    L.PosSemidef := by
  have hHerm : L.IsHermitian := by
    have hstar : Tendsto (fun n => star (P n)) atTop (𝓝 (star L)) :=
      (continuous_star.tendsto L).comp htend
    have heq : (fun n => star (P n)) = P := funext fun n => (hP n).isHermitian
    rw [heq] at hstar
    exact tendsto_nhds_unique hstar htend
  refine ⟨hHerm, fun v => ?_⟩
  let qf : Mat κ → ℂ := fun X => v.sum fun i xi => v.sum fun j xj => star xi * X i j * xj
  have hcont : Continuous qf := by
    unfold qf Finsupp.sum
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul (continuous_apply_apply i j)).mul continuous_const
  have hq : Tendsto (fun n => qf (P n)) atTop (𝓝 (qf L)) :=
    (hcont.tendsto L).comp htend
  have hC : IsClosed ((fun r : ℝ => (r : ℂ)) '' Set.Ici 0) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  have hmem : qf L ∈ (fun r : ℝ => (r : ℂ)) '' Set.Ici 0 :=
    hC.mem_of_tendsto hq (Eventually.of_forall fun n => by
      have hnn := (hP n).2 v
      rw [Complex.nonneg_iff] at hnn
      exact ⟨(qf (P n)).re, hnn.1, Complex.ext (by simp) (by simp only [Complex.ofReal_im]; exact hnn.2)⟩)
  obtain ⟨r, hr, heq⟩ := hmem
  change 0 ≤ qf L
  rw [← heq]
  exact Complex.nonneg_iff.mpr ⟨by simpa using Set.mem_Ici.mp hr, by simp⟩

/-- **(G2) `MatrixFlow`**: a Lindblad-type matrix flow `M' = G M + M Gᴴ + ∑ V M Vᴴ`
preserves positive semidefiniteness for `0 ≤ u`. -/
theorem matrixFlow_proved : MatrixFlow := by
  intro κ _ _ c G V M hderiv hM0 u hu
  by_cases hne : Nonempty κ
  swap
  · haveI : IsEmpty κ := not_nonempty_iff.mp hne
    have h0 : M u = 0 := by ext a; exact isEmptyElim a
    rw [h0]
    exact Matrix.PosSemidef.zero
  haveI : Nonempty κ := hne
  let T : Map κ := both G 1 + both 1 G + ∑ e : Fin c, both (V e) (V e)
  have hT_apply : ∀ X : Mat κ, T X = G * X + X * Gᴴ + ∑ e : Fin c, V e * X * (V e)ᴴ := by
    intro X
    simp [T, both_apply]
  have hM_deriv : ∀ t : ℝ, HasDerivAt M (T (M t)) t := fun t => by
    rw [hT_apply]
    exact hasDerivAt_matrix_of_entries (fun a b => hderiv a b t)
  have hMu : M u = (exponential (u • T)) (M 0) :=
    linear_ode_exp_unique T M hM_deriv u
  let A : Map κ := u • T
  let B : Map κ := both (u • G) (u • G)
  let step : ℕ → Map κ := fun n => (1 : Map κ) + (n : ℝ)⁻¹ • (A + (n : ℝ)⁻¹ • B)
  have hstep_eq : ∀ (n : ℕ) (X : Mat κ),
      step n X =
        ((1 : Mat κ) + (n : ℝ)⁻¹ • (u • G)) * X * ((1 : Mat κ) + (n : ℝ)⁻¹ • (u • G))ᴴ +
        (n : ℝ)⁻¹ • ∑ e : Fin c, (Real.sqrt u • V e) * X * (Real.sqrt u • V e)ᴴ := by
    intro n X
    have hVsum : ∀ e : Fin c, (Real.sqrt u • V e) * X * (Real.sqrt u • V e)ᴴ =
        u • (V e * X * (V e)ᴴ) := by
      intro e
      rw [Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        smul_smul, Real.mul_self_sqrt hu]
    simp_rw [hVsum, ← Finset.smul_sum]
    have h1 : ((1 : Mat κ) + (n : ℝ)⁻¹ • (u • G)) * X * ((1 : Mat κ) + (n : ℝ)⁻¹ • (u • G))ᴴ =
        X + (n : ℝ)⁻¹ • (u • (G * X + X * Gᴴ)) +
        ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) • ((u • G) * X * (u • G)ᴴ) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        star_trivial, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        smul_add, smul_smul]
      module
    rw [h1]
    simp only [step, A, B, _root_.add_apply, _root_.smul_apply, one_apply_eq_self, hT_apply,
      both_apply, smul_add, smul_smul]
    abel
  have hstep_psd : ∀ (n : ℕ) {X : Mat κ}, X.PosSemidef → (step n X).PosSemidef := by
    intro n X hX
    rw [hstep_eq n X]
    refine (hX.mul_mul_conjTranspose_same _).add ?_
    refine posSemidef_real_smul ?_ (by positivity)
    exact posSemidef_sum Finset.univ _ fun e _ => hX.mul_mul_conjTranspose_same _
  have hpow_psd : ∀ (n k : ℕ), ((step n ^ k) (M 0)).PosSemidef := by
    intro n k
    induction k with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hM0
    | succ k ih =>
      simp only [pow_succ', mul_apply_eq_comp]
      exact hstep_psd n ih
  have hlim_op : Tendsto (fun n : ℕ => step (n + 1) ^ (n + 1)) atTop
      (𝓝 (exponential (u • T))) := by
    have h := (TwistedVacuum.exponential_limit A B).comp (tendsto_add_atTop_nat 1)
    exact h
  have hlim_mat : Tendsto (fun n : ℕ => (step (n + 1) ^ (n + 1)) (M 0)) atTop (𝓝 (M u)) := by
    rw [hMu]
    exact ((ContinuousLinearMap.apply ℝ (Mat κ) (M 0)).continuous.tendsto _).comp hlim_op
  exact posSemidef_of_tendsto (fun n => hpow_psd (n + 1) (n + 1)) hlim_mat

end MatrixFlowProof

/-! ## 2. Finite dimensionality of `Grass n` and Clause `(G3) FlowGram` -/

section FlowGramProof

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma grass_module_finite : Module.Finite ℂ (Grass n) := by
  classical
  let S : Finset (Grass n) := Finset.univ.image fun s : Finset n =>
    (s.toList.map gen).prod
  refine Module.Finite.of_fg_top ?_
  rw [Submodule.fg_iff_exists_fin_generating_family]
  -- Better: show `Submodule.span ℂ (S : Set (Grass n)) = ⊤`!
  have hspan : Submodule.span ℂ (S : Set (Grass n)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    suffices hx : x ∈ Submodule.span ℂ (S : Set (Grass n)) from hx
    have hlist_mem : ∀ l : List n, (l.map gen).prod ∈ Submodule.span ℂ (S : Set (Grass n)) := by
      intro l
      have hgen_mul : ∀ (p : n) (s : Finset n),
          gen p * (s.toList.map gen).prod ∈ Submodule.span ℂ (S : Set (Grass n)) := by
        intro p s
        by_cases hp : p ∈ s
        · have hmem : p ∈ s.toList := Finset.mem_toList.mpr hp
          have hzero : ∀ (m : List n), p ∈ m → gen p * (m.map gen).prod = 0 := by
            intro m
            induction m with
            | nil => intro h; cases h
            | cons q m ih =>
              intro hm
              simp only [List.map_cons, List.prod_cons]
              rcases List.mem_cons.mp hm with rfl | hm'
              · rw [← mul_assoc, show gen p * gen p = 0 from ExteriorAlgebra.ι_sq_zero _, zero_mul]
              · rw [← mul_assoc, gen_anticomm p q, neg_mul, mul_assoc, ih hm', mul_zero, neg_zero]
          rw [hzero s.toList hmem]
          exact Submodule.zero_mem _
        · have hperm : (p :: s.toList).Perm (insert p s).toList := by
            refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr ?_
            · rw [List.nodup_cons]
              exact ⟨fun h => hp (Finset.mem_toList.mp h), Finset.nodup_toList s⟩
            · intro q; simp
          have hperm_prod : ∀ {l₁ l₂ : List n}, l₁.Perm l₂ →
              (l₁.map gen).prod = (l₂.map gen).prod ∨ (l₁.map gen).prod = -(l₂.map gen).prod := by
            intro l₁ l₂ h
            induction h with
            | nil => left; rfl
            | cons a _ ih =>
              simp only [List.map_cons, List.prod_cons]
              rcases ih with h | h
              · left; rw [h]
              · right; rw [h, mul_neg]
            | swap a b l =>
              right
              simp only [List.map_cons, List.prod_cons, ← mul_assoc, gen_anticomm b a, neg_mul]
            | trans _ _ ih₁ ih₂ =>
              rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
              · left; rw [h₁, h₂]
              · right; rw [h₁, h₂]
              · right; rw [h₁, h₂]
              · left; rw [h₁, h₂, neg_neg]
          have hmemS : ((insert p s).toList.map gen).prod ∈ Submodule.span ℂ (S : Set (Grass n)) := by
            apply Submodule.subset_span
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun t : Finset n => (t.toList.map gen).prod)
              (Finset.mem_univ (insert p s)))
          rcases hperm_prod hperm with h | h
          · rw [← List.prod_cons, ← List.map_cons, h]; exact hmemS
          · rw [← List.prod_cons, ← List.map_cons, h]; exact Submodule.neg_mem _ hmemS
      have hgen_span : ∀ (p : n) (y : Grass n),
          y ∈ Submodule.span ℂ (S : Set (Grass n)) →
          gen p * y ∈ Submodule.span ℂ (S : Set (Grass n)) := by
        intro p y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_image] at hz
          obtain ⟨s, _, rfl⟩ := hz
          exact hgen_mul p s
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      induction l with
      | nil =>
        have h1 : (1 : Grass n) = ((∅ : Finset n).toList.map gen).prod := by simp
        rw [List.map_nil, List.prod_nil, h1]
        apply Submodule.subset_span
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun t : Finset n => (t.toList.map gen).prod)
          (Finset.mem_univ (∅ : Finset n)))
      | cons p l ih =>
        simp only [List.map_cons, List.prod_cons]
        exact hgen_span p _ ih
    have hmul_span : ∀ (x y : Grass n),
        x ∈ Submodule.span ℂ (S : Set (Grass n)) →
        y ∈ Submodule.span ℂ (S : Set (Grass n)) →
        x * y ∈ Submodule.span ℂ (S : Set (Grass n)) := by
      intro x y hx hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_image] at hz
        obtain ⟨s, _, rfl⟩ := hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · intro w hw
          rw [Finset.mem_coe, Finset.mem_image] at hw
          obtain ⟨t, _, rfl⟩ := hw
          rw [← List.prod_append, ← List.map_append]
          exact hlist_mem (s.toList ++ t.toList)
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    clear ‹x ∈ ⊤›
    induction x using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (by simpa using hlist_mem [])
    | ι v =>
      have hv : v = ∑ p : n, v p • (Pi.single p 1 : n → ℂ) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      refine Submodule.sum_mem _ fun p _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ (v p) (by simpa [gen] using hlist_mem [p])
    | mul a b ha hb => exact hmul_span a b ha hb
    | add a b ha hb => exact Submodule.add_mem _ ha hb
  exact ⟨S.card, fun i => (S.equivFin.symm i).1, by
    rw [← hspan]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
    · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩⟩

private lemma grass_ode_unique (L : Grass n →ₗ[ℂ] Grass n) (Δ : ℝ → Grass n)
    (hderiv : ∀ (φ : Grass n →ₗ[ℂ] ℂ) (u : ℝ), HasDerivAt (fun t => φ (Δ t)) (φ (L (Δ u))) u)
    (h0 : Δ 0 = 0) (u : ℝ) : Δ u = 0 := by
  haveI : Module.Finite ℂ (Grass n) := grass_module_finite
  let d := Module.finrank ℂ (Grass n)
  let b : Module.Basis (Fin d) ℂ (Grass n) := Module.finBasis ℂ (Grass n)
  by_cases hd : 0 < d
  swap
  · haveI : IsEmpty (Fin d) := ⟨fun i => by have := i.isLt; omega⟩
    exact b.repr.injective (by ext i; exact isEmptyElim i)
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let v : ℝ → (Fin d → ℂ) := fun t i => b.repr (Δ t) i
  let A : Mat (Fin d) := LinearMap.toMatrix b b L
  have hv_deriv : ∀ (i : Fin d) (t : ℝ), HasDerivAt (fun s => v s i) ((A *ᵥ v t) i) t := by
    intro i t
    have hφ := hderiv (b.coord i) t
    refine hφ.congr_deriv ?_
    change b.repr (L (Δ t)) i = (LinearMap.toMatrix b b L *ᵥ b.repr (Δ t)) i
    rw [LinearMap.toMatrix_mulVec_repr]
  let X : ℝ → Mat (Fin d) := fun t => Matrix.of fun i _ => v t i
  let T : Map (Fin d) := both A 1
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (T (X t)) t := fun t => by
    apply hasDerivAt_matrix_of_entries
    intro i j
    have h := hv_deriv i t
    refine h.congr_deriv ?_
    change (A *ᵥ v t) i = (A * X t * (1 : Mat (Fin d))ᴴ) i j
    rw [Matrix.conjTranspose_one, mul_one, Matrix.mul_apply]
    rfl
  have hXu := linear_ode_exp_unique T X hX_deriv u
  have hX0 : X 0 = 0 := by
    ext i j
    simp [X, v, h0]
  rw [hX0, map_zero] at hXu
  have hv0 : b.repr (Δ u) = 0 := by
    ext i
    by_cases hd : 0 < d
    · have hi := congrFun (congrFun hXu i) ⟨0, hd⟩
      simpa [X, v] using hi
    · exact Fin.elim0 (⟨i.val, by omega⟩ : Fin 0)
  exact b.repr.injective (by simpa using hv0)

private lemma posSemidef_rankOne {κ : Type} (w : κ → ℂ) :
    (Matrix.of fun x y : κ => conj (w x) * w y).PosSemidef := by
  refine ⟨by ext x y; simp [Matrix.conjTranspose_apply, mul_comm], fun v => ?_⟩
  have hq : (v.sum fun i xi => v.sum fun j xj => star xi * (conj (w i) * w j) * xj) =
      (∑ i ∈ v.support, star (v i) * conj (w i)) *
        conj (∑ j ∈ v.support, star (v j) * conj (w j)) := by
    unfold Finsupp.sum
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [map_mul, Complex.star_def, starRingEnd_self_apply, starRingEnd_self_apply]
    ring
  change 0 ≤ v.sum fun i xi => v.sum fun j xj => star xi * (conj (w i) * w j) * xj
  have hsq : ((‖∑ i ∈ v.support, star (v i) * conj (w i)‖ : ℂ) ^ 2) =
      ((‖∑ i ∈ v.support, star (v i) * conj (w i)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hq, Complex.mul_conj', hsq, Complex.nonneg_iff]
  exact ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _, by rw [Complex.ofReal_im]⟩

private lemma hasDerivAt_exponential_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] (T : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (exponential (s • T)) x) (T ((exponential (t • T)) x)) t := by
  have h1 := hasDerivAt_exp_smul_const T t
  have hcomm : NormedSpace.exp (t • T) * T = T * NormedSpace.exp (t • T) := by
    letI : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
    exact ((Commute.refl T).smul_left t).exp_left.eq
  rw [hcomm] at h1
  exact (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t h1

private lemma tendsto_exponential_series_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] (T : E →L[ℝ] E) (x : E) (t : ℝ) :
    Tendsto (fun N : Finset ℕ => ∑ k ∈ N, (((k.factorial : ℝ)⁻¹ • (t • T) ^ k) x))
      atTop (𝓝 ((exponential (t • T)) x)) := by
  letI : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • T)
  have hx := ((ContinuousLinearMap.apply ℝ E x).continuous.tendsto _).comp hsum
  refine hx.congr fun N => ?_
  simp

private lemma exponential_zero_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] (T : E →L[ℝ] E) (x : E) :
    (exponential ((0 : ℝ) • T)) x = x := by
  unfold exponential
  rw [zero_smul, NormedSpace.exp_zero]
  rfl

/-- **(G3) `FlowGram`**: a Grassmann linear flow whose generator satisfies `SplitBy θ A L`
preserves `Gram θ A` for `0 ≤ u`. -/
theorem flowGram_proved : FlowGram := by
  intro n ι _ _ _ _ θ A L Φ hθ_add hθ_smul hsplit hderiv hΦ0 u hu
  have hθ_zero : θ 0 = 0 := by simpa using hθ_smul 0 0
  have hθ_sum : ∀ {α : Type} (s : Finset α) (f : α → Grass n),
      θ (∑ a ∈ s, f a) = ∑ a ∈ s, θ (f a) := by
    classical
    intro α s f
    induction s using Finset.induction_on with
    | empty => simp [hθ_zero]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hθ_add, ih]
  haveI : Module.Finite ℂ (Grass n) := grass_module_finite
  let A_sub (p : ℤˣ) : Submodule ℂ (Grass n) :=
    { carrier := {x | x ∈ A ∧ OfParity p x}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
        unfold OfParity at ha hb ⊢; rw [map_add, ha.2, hb.2, smul_add]⟩
      zero_mem' := ⟨zero_mem A, by simp [OfParity]⟩
      smul_mem' := fun c {x} hx => ⟨Subalgebra.smul_mem A hx.1 c, by
        unfold OfParity at hx ⊢; rw [map_smul, hx.2, smul_comm]⟩ }
  let de := Module.finrank ℂ (A_sub 1)
  let do_ := Module.finrank ℂ (A_sub (-1))
  let be : Module.Basis (Fin de) ℂ (A_sub 1) := Module.finBasis ℂ (A_sub 1)
  let bo : Module.Basis (Fin do_) ℂ (A_sub (-1)) := Module.finBasis ℂ (A_sub (-1))
  let B := Fin de ⊕ Fin do_
  let bVec : B → Grass n := Sum.elim (fun p => (be p).1) (fun p => (bo p).1)
  let bPar : B → ℤˣ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hb_prop : ∀ p : B, bVec p ∈ A ∧ OfParity (bPar p) (bVec p) := by
    rintro (p | p)
    · exact (be p).2
    · exact (bo p).2
  -- Coordinate expansion of any `x ∈ A` of parity `s`
  let coord (s : ℤˣ) (x : Grass n) (hx : x ∈ A ∧ OfParity s x) : B → ℂ := fun p =>
    match p with
    | Sum.inl q => if hs : s = 1 then be.repr ⟨x, hs ▸ hx⟩ q else 0
    | Sum.inr q => if hs : s = -1 then bo.repr ⟨x, hs ▸ hx⟩ q else 0
  have hcoord_par : ∀ s x hx p, bPar p ≠ s → coord s x hx p = 0 := by
    intro s x hx p hp
    rcases p with q | q
    · dsimp only [bPar, Sum.elim_inl] at hp
      simp [coord, Ne.symm hp]
    · dsimp only [bPar, Sum.elim_inr] at hp
      simp [coord, Ne.symm hp]
  have hcoord_sum : ∀ s x (hx : x ∈ A ∧ OfParity s x),
      ∑ p : B, coord s x hx p • bVec p = x := by
    intro s x hx
    rw [Fintype.sum_sum_type]
    rcases Int.units_eq_one_or s with rfl | rfl
    · have h2 : (∑ q : Fin do_, coord 1 x hx (Sum.inr q) • bVec (Sum.inr q)) = 0 :=
        Finset.sum_eq_zero fun q _ => by simp [coord]
      rw [h2, add_zero]
      have hv : (∑ q : Fin de, be.repr ⟨x, hx⟩ q • (be q).1) = x := by
        have h1 : (∑ q : Fin de, be.repr ⟨x, hx⟩ q • (be q : A_sub 1)) = ⟨x, hx⟩ :=
          be.sum_repr ⟨x, hx⟩
        have h2 := congrArg Subtype.val h1
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h2
      simpa only [coord, bVec, ↓reduceDIte, Sum.elim_inl] using hv
    · have h1 : (∑ q : Fin de, coord (-1) x hx (Sum.inl q) • bVec (Sum.inl q)) = 0 :=
        Finset.sum_eq_zero fun q _ => by simp [coord]
      rw [h1, zero_add]
      have hv : (∑ q : Fin do_, bo.repr ⟨x, hx⟩ q • (bo q).1) = x := by
        have h2 : (∑ q : Fin do_, bo.repr ⟨x, hx⟩ q • (bo q : A_sub (-1))) = ⟨x, hx⟩ :=
          bo.sum_repr ⟨x, hx⟩
        have h3 := congrArg Subtype.val h2
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h3
      simpa only [coord, bVec, ↓reduceDIte, Sum.elim_inr] using hv
  -- Extract `SplitBy` operators `D`, `V`
  obtain ⟨c, D, V, hDV_mem, hSplit⟩ := hsplit
  let κ := ι × B
  -- Build matrices `Gmat` and `Wmat e` on `κ = ι × B`
  let dC (i : ι) (r p : B) : ℂ :=
    coord (bPar p) (D i (bVec p)) (hDV_mem i (bPar p) (bVec p) (hb_prop p).1 (hb_prop p).2).1 r
  let vC (e : Fin c) (i : ι) (r p : B) : ℂ :=
    coord (-bPar p) (V e i (bVec p)) ((hDV_mem i (bPar p) (bVec p) (hb_prop p).1 (hb_prop p).2).2 e) r
  have hD_exp : ∀ i p, D i (bVec p) = ∑ r : B, dC i r p • bVec r := fun i p =>
    (hcoord_sum (bPar p) (D i (bVec p))
      (hDV_mem i (bPar p) (bVec p) (hb_prop p).1 (hb_prop p).2).1).symm
  have hV_exp : ∀ e i p, V e i (bVec p) = ∑ r : B, vC e i r p • bVec r := fun e i p =>
    (hcoord_sum (-bPar p) (V e i (bVec p))
      ((hDV_mem i (bPar p) (bVec p) (hb_prop p).1 (hb_prop p).2).2 e)).symm
  have hdC_par : ∀ i r p, bPar r ≠ bPar p → dC i r p = 0 := fun i r p h =>
    hcoord_par (bPar p) (D i (bVec p))
      (hDV_mem i (bPar p) (bVec p) (hb_prop p).1 (hb_prop p).2).1 r h
  have hvC_par : ∀ e i r p, bPar r ≠ -bPar p → vC e i r p = 0 := fun e i r p h =>
    hcoord_par (-bPar p) (V e i (bVec p))
      ((hDV_mem i (bPar p) (bVec p) (hb_prop p).1 (hb_prop p).2).2 e) r h
  let Gmat : Mat κ := Matrix.of fun x y => if x.1 = y.1 then conj (dC x.1 x.2 y.2) else 0
  let Wmat : Fin c → Mat κ := fun e =>
    Matrix.of fun x y => if x.1 = y.1 then conj (vC e x.1 x.2 y.2) else 0
  -- Build initial matrix `M₀` from `Gram θ A (Φ 0)`
  obtain ⟨k₀, s₀, Y₀, hY₀, hΦ0_eq⟩ := hΦ0
  let c₀ (a : Fin k₀) (x : κ) : ℂ := coord (s₀ a) (Y₀ a x.1) (hY₀ a x.1) x.2
  let M₀ : Mat κ := ∑ a : Fin k₀, Matrix.of fun x y => conj (c₀ a x) * c₀ a y
  have hM₀_psd : M₀.PosSemidef :=
    posSemidef_sum Finset.univ _ fun a _ => posSemidef_rankOne (c₀ a)
  -- Define `M(t) = exp (t • T) (M₀)`
  by_cases hκne : Nonempty κ
  swap
  · haveI : IsEmpty κ := not_nonempty_iff.mp hκne
    -- Either `ι` is empty or `B` is empty (in which case `A_sub 1` and `A_sub (-1)` are both 0, so `Φ 0 = 0` and `Φ u = 0`)
    refine ⟨0, Fin.elim0, Fin.elim0, fun a => Fin.elim0 a, fun i j => ?_⟩
    have hB_empty : IsEmpty B := ⟨fun p => hκne ⟨(i, p)⟩⟩
    have hΦ0_zero : Φ 0 i j = 0 := by
      rw [hΦ0_eq i j]
      apply Finset.sum_eq_zero; intro a _
      have hYi : Y₀ a i = 0 := by
        rw [← hcoord_sum (s₀ a) (Y₀ a i) (hY₀ a i)]
        exact Finset.sum_eq_zero fun p _ => isEmptyElim p
      rw [hYi, hθ_zero, zero_mul]
    rw [grass_ode_unique (L i j) (fun t => Φ t i j) (hderiv i j) hΦ0_zero u]
    simp
  haveI : Nonempty κ := hκne
  let T : Map κ := both Gmat 1 + both 1 Gmat + ∑ e : Fin c, both (Wmat e) (Wmat e)
  let M : ℝ → Mat κ := fun t => (exponential (t • T)) M₀
  have hM_deriv : ∀ t : ℝ, HasDerivAt M (T (M t)) t := fun t =>
    hasDerivAt_exponential_apply T M₀ t
  have hM_entry_deriv : ∀ a b t, HasDerivAt (fun s => M s a b)
      ((Gmat * M t + M t * Gmatᴴ + ∑ e, Wmat e * M t * (Wmat e)ᴴ) a b) t := by
    intro a b t
    have hlin : (fun X : Mat κ => X a b) =
        (LinearMap.toContinuousLinearMap
          { toFun := fun X : Mat κ => X a b
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl } : Mat κ →L[ℝ] ℂ) := rfl
    have h := (LinearMap.toContinuousLinearMap
      { toFun := fun X : Mat κ => X a b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } : Mat κ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hM_deriv t)
    refine h.congr_deriv ?_
    simp [T, both_apply]
  have hMu_psd : (M u).PosSemidef :=
    matrixFlow_proved κ c Gmat Wmat M hM_entry_deriv (by
      change (exponential ((0 : ℝ) • T) M₀).PosSemidef
      rw [exponential_zero_apply]
      exact hM₀_psd) u hu
  -- Show `M t` is parity-block-diagonal for ALL `t`!
  let IsBlockDiag (X : Mat κ) : Prop :=
    ∀ i p j q, bPar p ≠ bPar q → X (i, p) (j, q) = 0
  have hM₀_bd : IsBlockDiag M₀ := by
    intro i p j q hpq
    dsimp only [M₀]
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero; intro a _
    simp only [Matrix.of_apply, c₀]
    by_cases hp : bPar p = s₀ a
    · have hq : bPar q ≠ s₀ a := fun h => hpq (hp.trans h.symm)
      rw [hcoord_par (s₀ a) (Y₀ a j) (hY₀ a j) q hq, mul_zero]
    · rw [hcoord_par (s₀ a) (Y₀ a i) (hY₀ a i) p hp, map_zero, zero_mul]
  have hT_bd : ∀ X : Mat κ, IsBlockDiag X → IsBlockDiag (T X) := by
    intro X hX i p j q hpq
    have hT_apply : T X = Gmat * X + X * Gmatᴴ + ∑ e : Fin c, Wmat e * X * (Wmat e)ᴴ := by
      simp [T, both_apply]
    rw [hT_apply, Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply]
    have h1 : (Gmat * X) (i, p) (j, q) = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro ⟨i', r⟩ _
      by_cases hi : i = i'
      · subst hi
        by_cases hr : bPar p = bPar r
        · rw [hX i r j q (hr ▸ hpq), mul_zero]
        · simp [Gmat, hdC_par i p r hr]
      · simp [Gmat, hi]
    have h2 : (X * Gmatᴴ) (i, p) (j, q) = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro ⟨j', s⟩ _
      by_cases hj : j = j'
      · subst hj
        by_cases hs : bPar q = bPar s
        · rw [hX i p j s (hs ▸ hpq), zero_mul]
        · simp [Gmat, Matrix.conjTranspose_apply, hdC_par j q s hs]
      · simp [Gmat, Matrix.conjTranspose_apply, hj]
    have h3 : (∑ e : Fin c, (Wmat e * X * (Wmat e)ᴴ) (i, p) (j, q)) = 0 := by
      apply Finset.sum_eq_zero; intro e _
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro ⟨j', s⟩ _
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_eq_zero; intro ⟨i', r⟩ _
      by_cases hi : i = i'
      · subst hi
        by_cases hj : j = j'
        · subst hj
          by_cases hr : bPar p = -bPar r
          · by_cases hs : bPar q = -bPar s
            · have hrs : bPar r ≠ bPar s := fun h => hpq (by rw [hr, hs, h])
              rw [hX i r j s hrs, mul_zero, zero_mul]
            · simp [Wmat, Matrix.conjTranspose_apply, hvC_par e j q s hs]
          · simp [Wmat, hvC_par e i p r hr]
        · simp [Wmat, Matrix.conjTranspose_apply, hj]
      · simp [Wmat, hi]
    rw [h1, h2, h3, add_zero, add_zero]
  have hM_bd : ∀ t : ℝ, IsBlockDiag (M t) := by
    intro t
    have hpow_bd : ∀ k : ℕ, IsBlockDiag (((t • T) ^ k) M₀) := by
      intro k
      induction k with
      | zero => simpa using hM₀_bd
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        intro i p j q hpq
        simp only [_root_.smul_apply, Matrix.smul_apply, hT_bd _ ih i p j q hpq,
          smul_zero]
    intro i p j q hpq
    have hentry : Tendsto
        (fun N : Finset ℕ => ∑ k ∈ N, (((k.factorial : ℝ)⁻¹ • (t • T) ^ k) M₀) (i, p) (j, q))
        atTop (𝓝 (M t (i, p) (j, q))) := by
      have h1 := ((continuous_apply_apply (i, p) (j, q)).tendsto _).comp
        (tendsto_exponential_series_apply T M₀ t)
      refine h1.congr fun N => ?_
      simp [Matrix.sum_apply]
    have hzero : (fun N : Finset ℕ => ∑ k ∈ N, (((k.factorial : ℝ)⁻¹ • (t • T) ^ k) M₀) (i, p) (j, q)) =
        fun _ => 0 := by
      funext N
      apply Finset.sum_eq_zero; intro k _
      change ((k.factorial : ℝ)⁻¹ • (((t • T) ^ k) M₀)) (i, p) (j, q) = 0
      rw [Matrix.smul_apply, hpow_bd k i p j q hpq, smul_zero]
    rw [hzero] at hentry
    exact tendsto_nhds_unique hentry tendsto_const_nhds
  -- Define `Ψ t i j` and show `Ψ t i j = Φ t i j` for all `t, i, j`!
  let Ψ : ℝ → ι → ι → Grass n := fun t i j =>
    ∑ p : B, ∑ q : B, M t (i, p) (j, q) • (θ (bVec p) * bVec q)
  have hΨ0 : ∀ i j, Ψ 0 i j = Φ 0 i j := by
    intro i j
    rw [hΦ0_eq i j]
    dsimp only [Ψ, M]
    simp only [exponential_zero_apply, M₀, Matrix.sum_apply, Matrix.of_apply]
    simp_rw [Finset.sum_smul]
    calc
      (∑ p : B, ∑ q : B, ∑ a : Fin k₀,
          (conj (c₀ a (i, p)) * c₀ a (j, q)) • (θ (bVec p) * bVec q))
          = ∑ p : B, ∑ a : Fin k₀, ∑ q : B,
              (conj (c₀ a (i, p)) * c₀ a (j, q)) • (θ (bVec p) * bVec q) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin k₀, ∑ p : B, ∑ q : B,
              (conj (c₀ a (i, p)) * c₀ a (j, q)) • (θ (bVec p) * bVec q) :=
            Finset.sum_comm
      _ = ∑ a : Fin k₀, θ (Y₀ a i) * Y₀ a j := by
            apply Finset.sum_congr rfl; intro a _
            have hYi : Y₀ a i = ∑ p : B, c₀ a (i, p) • bVec p :=
              (hcoord_sum (s₀ a) (Y₀ a i) (hY₀ a i)).symm
            have hYj : Y₀ a j = ∑ q : B, c₀ a (j, q) • bVec q :=
              (hcoord_sum (s₀ a) (Y₀ a j) (hY₀ a j)).symm
            conv_rhs => rw [hYi, hYj, hθ_sum]
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl; intro p _
            apply Finset.sum_congr rfl; intro q _
            rw [hθ_smul, smul_mul_smul_comm]
  have hL_Ψ : ∀ t i j, L i j (Ψ t i j) =
      ∑ p : B, ∑ q : B,
        (Gmat * M t + M t * Gmatᴴ + ∑ e : Fin c, Wmat e * M t * (Wmat e)ᴴ) (i, p) (j, q) •
          (θ (bVec p) * bVec q) := by
    intro t i j
    dsimp only [Ψ]
    rw [map_sum]
    have hstep : ∀ p : B,
        L i j (∑ q : B, M t (i, p) (j, q) • (θ (bVec p) * bVec q)) =
        ∑ q : B, M t (i, p) (j, q) •
          (θ (D i (bVec p)) * bVec q + θ (bVec p) * D j (bVec q) +
            ∑ e : Fin c, θ (V e i (bVec p)) * V e j (bVec q)) := by
      intro p
      rw [map_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [map_smul]
      by_cases hpq : bPar p = bPar q
      · congr 1
        exact hSplit i j (bPar p) (bVec p) (hb_prop p).1 (bVec q) (hb_prop q).1
          (hb_prop p).2 (hpq ▸ (hb_prop q).2)
      · rw [hM_bd t i p j q hpq, zero_smul, zero_smul]
    simp_rw [hstep, smul_add, Finset.sum_add_distrib]
    simp_rw [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · -- First term: `Gmat * M t`
        have h1 : (∑ p : B, ∑ q : B, M t (i, p) (j, q) • (θ (D i (bVec p)) * bVec q)) =
            ∑ p : B, ∑ q : B, ∑ r : B,
              (conj (dC i r p) * M t (i, p) (j, q)) • (θ (bVec r) * bVec q) := by
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          rw [hD_exp i p, hθ_sum, Finset.sum_mul, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [hθ_smul, smul_mul_assoc, smul_smul, mul_comm]
        rw [h1]
        -- Swap `p, q, r` → `r, q, p`
        calc
          _ = ∑ p : B, ∑ r : B, ∑ q : B, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : B, ∑ p : B, ∑ q : B, _ := Finset.sum_comm
          _ = ∑ r : B, ∑ q : B, ∑ p : B, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : B, ∑ q : B, (Gmat * M t) (i, r) (j, q) • (θ (bVec r) * bVec q) := by
                apply Finset.sum_congr rfl; intro r _
                apply Finset.sum_congr rfl; intro q _
                rw [← Finset.sum_smul]
                congr 1
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
                · apply Finset.sum_congr rfl; intro p _; simp [Gmat]
                · intro i' _ hi'; apply Finset.sum_eq_zero; intro p _; simp [Gmat, Ne.symm hi']
                · simp
      · -- Second term: `M t * Gmatᴴ`
        have h2 : (∑ p : B, ∑ q : B, M t (i, p) (j, q) • (θ (bVec p) * D j (bVec q))) =
            ∑ p : B, ∑ q : B, ∑ s : B,
              (M t (i, p) (j, q) * dC j s q) • (θ (bVec p) * bVec s) := by
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          rw [hD_exp j q, Finset.mul_sum, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro s _
          rw [mul_smul_comm, smul_smul]
        rw [h2]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [← Finset.sum_smul]
        congr 1
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
        · apply Finset.sum_congr rfl; intro q _
          simp [Gmat, Matrix.conjTranspose_apply]
        · intro j' _ hj'; apply Finset.sum_eq_zero; intro q _
          simp [Gmat, Matrix.conjTranspose_apply, Ne.symm hj']
        · simp
    · -- Third term: `∑ e, Wmat e * M t * (Wmat e)ᴴ`
      simp_rw [Matrix.sum_apply]
      have hLswap : (∑ p : B, ∑ q : B, M t (i, p) (j, q) •
          ∑ e : Fin c, θ (V e i (bVec p)) * V e j (bVec q)) =
          ∑ e : Fin c, ∑ p : B, ∑ q : B,
            M t (i, p) (j, q) • (θ (V e i (bVec p)) * V e j (bVec q)) := by
        simp_rw [Finset.smul_sum]
        calc
          _ = ∑ p : B, ∑ e : Fin c, ∑ q : B, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ e : Fin c, ∑ p : B, ∑ q : B, _ := Finset.sum_comm
      have hRswap : (∑ p : B, ∑ q : B,
          (∑ e : Fin c, (Wmat e * M t * (Wmat e)ᴴ) (i, p) (j, q)) • (θ (bVec p) * bVec q)) =
          ∑ e : Fin c, ∑ p : B, ∑ q : B,
            (Wmat e * M t * (Wmat e)ᴴ) (i, p) (j, q) • (θ (bVec p) * bVec q) := by
        simp_rw [Finset.sum_smul]
        calc
          _ = ∑ p : B, ∑ e : Fin c, ∑ q : B, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ e : Fin c, ∑ p : B, ∑ q : B, _ := Finset.sum_comm
      rw [hLswap, hRswap]
      apply Finset.sum_congr rfl; intro e _
      have h3 : (∑ p : B, ∑ q : B, M t (i, p) (j, q) • (θ (V e i (bVec p)) * V e j (bVec q))) =
          ∑ p : B, ∑ q : B, ∑ r : B, ∑ s : B,
            (conj (vC e i r p) * M t (i, p) (j, q) * vC e j s q) • (θ (bVec r) * bVec s) := by
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        rw [hV_exp e i p, hV_exp e j q, hθ_sum, Finset.sum_mul_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [hθ_smul, smul_mul_smul_comm, smul_smul]
        congr 1; ring
      rw [h3]
      calc
        _ = ∑ p : B, ∑ r : B, ∑ q : B, ∑ s : B, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : B, ∑ p : B, ∑ q : B, ∑ s : B, _ := Finset.sum_comm
        _ = ∑ r : B, ∑ p : B, ∑ s : B, ∑ q : B, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : B, ∑ s : B, ∑ p : B, ∑ q : B, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : B, ∑ s : B, (Wmat e * M t * (Wmat e)ᴴ) (i, r) (j, s) • (θ (bVec r) * bVec s) := by
              apply Finset.sum_congr rfl; intro r _
              apply Finset.sum_congr rfl; intro s _
              simp_rw [← Finset.sum_smul]
              congr 1
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
              · have hinner : ∀ q : B,
                    (Wmat e * M t) (i, r) (j, q) * (Wmat e)ᴴ (j, q) (j, s) =
                    ∑ p : B, conj (vC e i r p) * M t (i, p) (j, q) * vC e j s q := by
                  intro q
                  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
                  · rw [Finset.sum_mul]
                    apply Finset.sum_congr rfl; intro p _
                    simp [Wmat, Matrix.conjTranspose_apply]
                  · intro i' _ hi'
                    apply Finset.sum_eq_zero; intro p _; simp [Wmat, Ne.symm hi']
                  · simp
                simp_rw [hinner]
                exact Finset.sum_comm
              · intro j' _ hj'
                apply Finset.sum_eq_zero; intro q _
                simp [Wmat, Matrix.conjTranspose_apply, Ne.symm hj']
              · simp
  have hΨ_deriv : ∀ i j (φ : Grass n →ₗ[ℂ] ℂ) t,
      HasDerivAt (fun s => φ (Ψ s i j)) (φ (L i j (Ψ t i j))) t := by
    intro i j φ t
    rw [hL_Ψ t i j]
    dsimp only [Ψ]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
    exact (hM_entry_deriv (i, p) (j, q) t).mul_const _
  have hΦ_eq_Ψ : ∀ i j, Φ u i j = Ψ u i j := by
    intro i j
    have hΔ := grass_ode_unique (L i j) (fun t => Φ t i j - Ψ t i j)
      (fun φ t => by
        have h1 := hderiv i j φ t
        have h2 := hΨ_deriv i j φ t
        simpa only [map_sub] using h1.fun_sub h2)
      (by rw [hΨ0 i j, sub_self]) u
    exact sub_eq_zero.mp hΔ
  -- Spectral decomposition of even and odd blocks of `M u`!
  let Me : Mat (ι × Fin de) := Matrix.of fun x y => M u (x.1, Sum.inl x.2) (y.1, Sum.inl y.2)
  let Mo : Mat (ι × Fin do_) := Matrix.of fun x y => M u (x.1, Sum.inr x.2) (y.1, Sum.inr y.2)
  have hMe_psd : Me.PosSemidef :=
    hMu_psd.submatrix (fun x : ι × Fin de => (x.1, Sum.inl x.2))
  have hMo_psd : Mo.PosSemidef :=
    hMu_psd.submatrix (fun x : ι × Fin do_ => (x.1, Sum.inr x.2))
  let hMeH := hMe_psd.isHermitian
  let hMoH := hMo_psd.isHermitian
  let ke := Fintype.card (ι × Fin de)
  let ko := Fintype.card (ι × Fin do_)
  let ee := Fintype.equivFin (ι × Fin de)
  let eo := Fintype.equivFin (ι × Fin do_)
  let Ve : Mat (ι × Fin de) := hMeH.eigenvectorUnitary
  let Vo : Mat (ι × Fin do_) := hMoH.eigenvectorUnitary
  let Ye : Fin ke → ι → Grass n := fun a i =>
    let idx := ee.symm a
    ∑ p : Fin de,
      conj ((Real.sqrt (hMeH.eigenvalues idx) : ℂ) * Ve (i, p) idx) • (be p).1
  let Yo : Fin ko → ι → Grass n := fun a i =>
    let idx := eo.symm a
    ∑ p : Fin do_,
      conj ((Real.sqrt (hMoH.eigenvalues idx) : ℂ) * Vo (i, p) idx) • (bo p).1
  let sFin : Fin (ke + ko) → ℤˣ := fun a => if a.val < ke then 1 else -1
  let YFin : Fin (ke + ko) → ι → Grass n := fun a i =>
    if h : a.val < ke then Ye ⟨a.val, h⟩ i else Yo ⟨a.val - ke, by omega⟩ i
  refine ⟨ke + ko, sFin, YFin, ?_, ?_⟩
  · intro a i
    by_cases h : a.val < ke
    · simp only [sFin, YFin, if_pos h, dif_pos h]
      refine ⟨Subalgebra.sum_mem _ fun p _ => Subalgebra.smul_mem _ (be p).2.1 _, ?_⟩
      unfold OfParity
      rw [map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [map_smul, (be p).2.2, smul_comm]
    · simp only [sFin, YFin, if_neg h, dif_neg h]
      refine ⟨Subalgebra.sum_mem _ fun p _ => Subalgebra.smul_mem _ (bo p).2.1 _, ?_⟩
      unfold OfParity
      rw [map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [map_smul, (bo p).2.2, smul_comm]
  · intro i j
    rw [hΦ_eq_Ψ i j]
    change (∑ p : Fin de ⊕ Fin do_, ∑ q : Fin de ⊕ Fin do_,
      M u (i, p) (j, q) • (θ (bVec p) * bVec q)) = _
    rw [Fintype.sum_sum_type]
    conv_lhs => arg 1; arg 2; ext p; rw [Fintype.sum_sum_type]
    conv_lhs => arg 2; arg 2; ext p; rw [Fintype.sum_sum_type]
    have hzero_eo : (∑ p : Fin de, ∑ q : Fin do_,
        M u (i, Sum.inl p) (j, Sum.inr q) • (θ (bVec (Sum.inl p)) * bVec (Sum.inr q))) = 0 :=
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
        rw [hM_bd u i (Sum.inl p) j (Sum.inr q) (by simp [bPar]), zero_smul]
    have hzero_oe : (∑ p : Fin do_, ∑ q : Fin de,
        M u (i, Sum.inr p) (j, Sum.inl q) • (θ (bVec (Sum.inr p)) * bVec (Sum.inl q))) = 0 :=
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
        rw [hM_bd u i (Sum.inr p) j (Sum.inl q) (by simp [bPar]), zero_smul]
    simp_rw [Finset.sum_add_distrib]
    rw [hzero_eo, hzero_oe, add_zero, zero_add, Fin.sum_univ_add]
    have hL_even : (∑ a : Fin ke, θ (YFin (Fin.castAdd ko a) i) * YFin (Fin.castAdd ko a) j) =
        ∑ p : Fin de, ∑ q : Fin de,
          M u (i, Sum.inl p) (j, Sum.inl q) • (θ (bVec (Sum.inl p)) * bVec (Sum.inl q)) := by
      have hcast : ∀ a : Fin ke, YFin (Fin.castAdd ko a) = Ye a := fun a => by
        funext r; simp [YFin, a.isLt]
      simp_rw [hcast]
      have hexp : ∀ a : Fin ke, θ (Ye a i) * Ye a j =
          ∑ p : Fin de, ∑ q : Fin de,
            ((hMeH.eigenvalues (ee.symm a) : ℂ) * Ve (i, p) (ee.symm a) *
              conj (Ve (j, q) (ee.symm a))) • (θ (be p).1 * (be q).1) := by
        intro a
        dsimp only [Ye]
        rw [hθ_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        rw [hθ_smul, smul_mul_smul_comm]
        congr 1
        have hnn := hMe_psd.eigenvalues_nonneg (ee.symm a)
        rw [starRingEnd_self_apply, map_mul, Complex.conj_ofReal]
        have hsq : (Real.sqrt (hMeH.eigenvalues (ee.symm a)) : ℂ) *
            (Real.sqrt (hMeH.eigenvalues (ee.symm a)) : ℂ) = (hMeH.eigenvalues (ee.symm a) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
        calc
          (Real.sqrt (hMeH.eigenvalues (ee.symm a)) : ℂ) * Ve (i, p) (ee.symm a) *
              ((Real.sqrt (hMeH.eigenvalues (ee.symm a)) : ℂ) * conj (Ve (j, q) (ee.symm a)))
              = ((Real.sqrt (hMeH.eigenvalues (ee.symm a)) : ℂ) *
                  (Real.sqrt (hMeH.eigenvalues (ee.symm a)) : ℂ)) *
                  Ve (i, p) (ee.symm a) * conj (Ve (j, q) (ee.symm a)) := by ring
          _ = _ := by rw [hsq]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [← Finset.sum_smul]
      congr 1
      have hspec := congrFun (congrFun hMeH.spectral_theorem (i, p)) (j, q)
      change _ = Me (i, p) (j, q)
      rw [hspec]
      change ∑ a : Fin ke, _ = (Ve * diagonal (fun idx => (hMeH.eigenvalues idx : ℂ)) * star Ve) (i, p) (j, q)
      rw [Matrix.mul_apply, ← ee.symm.sum_comp]
      apply Finset.sum_congr rfl; intro a _
      rw [Matrix.mul_diagonal]
      change _ = Ve (i, p) (ee.symm a) * (hMeH.eigenvalues (ee.symm a) : ℂ) *
        conj (Ve (j, q) (ee.symm a))
      ring
    have hL_odd : (∑ a : Fin ko, θ (YFin (Fin.natAdd ke a) i) * YFin (Fin.natAdd ke a) j) =
        ∑ p : Fin do_, ∑ q : Fin do_,
          M u (i, Sum.inr p) (j, Sum.inr q) • (θ (bVec (Sum.inr p)) * bVec (Sum.inr q)) := by
      have hnat : ∀ a : Fin ko, YFin (Fin.natAdd ke a) = Yo a := fun a => by
        funext r
        simp [YFin]
      simp_rw [hnat]
      have hexp : ∀ a : Fin ko, θ (Yo a i) * Yo a j =
          ∑ p : Fin do_, ∑ q : Fin do_,
            ((hMoH.eigenvalues (eo.symm a) : ℂ) * Vo (i, p) (eo.symm a) *
              conj (Vo (j, q) (eo.symm a))) • (θ (bo p).1 * (bo q).1) := by
        intro a
        dsimp only [Yo]
        rw [hθ_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        rw [hθ_smul, smul_mul_smul_comm]
        congr 1
        have hnn := hMo_psd.eigenvalues_nonneg (eo.symm a)
        rw [starRingEnd_self_apply, map_mul, Complex.conj_ofReal]
        have hsq : (Real.sqrt (hMoH.eigenvalues (eo.symm a)) : ℂ) *
            (Real.sqrt (hMoH.eigenvalues (eo.symm a)) : ℂ) = (hMoH.eigenvalues (eo.symm a) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
        calc
          (Real.sqrt (hMoH.eigenvalues (eo.symm a)) : ℂ) * Vo (i, p) (eo.symm a) *
              ((Real.sqrt (hMoH.eigenvalues (eo.symm a)) : ℂ) * conj (Vo (j, q) (eo.symm a)))
              = ((Real.sqrt (hMoH.eigenvalues (eo.symm a)) : ℂ) *
                  (Real.sqrt (hMoH.eigenvalues (eo.symm a)) : ℂ)) *
                  Vo (i, p) (eo.symm a) * conj (Vo (j, q) (eo.symm a)) := by ring
          _ = _ := by rw [hsq]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [← Finset.sum_smul]
      congr 1
      have hspec := congrFun (congrFun hMoH.spectral_theorem (i, p)) (j, q)
      change _ = Mo (i, p) (j, q)
      rw [hspec]
      change ∑ a : Fin ko, _ = (Vo * diagonal (fun idx => (hMoH.eigenvalues idx : ℂ)) * star Vo) (i, p) (j, q)
      rw [Matrix.mul_apply, ← eo.symm.sum_comp]
      apply Finset.sum_congr rfl; intro a _
      rw [Matrix.mul_diagonal]
      change _ = Vo (i, p) (eo.symm a) * (hMoH.eigenvalues (eo.symm a) : ℂ) *
        conj (Vo (j, q) (eo.symm a))
      ring
    rw [hL_even, hL_odd]

end FlowGramProof

end
end TargetAuxiliaryPositive
