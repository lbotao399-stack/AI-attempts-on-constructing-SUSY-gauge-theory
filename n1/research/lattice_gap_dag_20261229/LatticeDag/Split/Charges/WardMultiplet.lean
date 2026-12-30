import LatticeDag.Split.Charges.WardLabels
import LatticeDag.Split.Charges.Improve
import LatticeDag.Charges
import WardProof.UnitaryDense

/-!
# Spin and algebra of the charges on labels, from the flux identities

`spin`: the charges on labels are spinors, if the current is a vector times a spinor under Euclidean rotations.
`mixed`: the mixed anticommutator is `a ∂`, if `Θ` has the flux `∂` and `Q̄ J` is `Θ` with improvements.
`square`: `Q Q = 0` on all labels, if it holds on `R` alone. All for a `Local` functional. No leaf here.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.WardLabels

open LatticeDag.Xi

variable {T : Theory}

/-! ## Spin -/

/-- The supercurrents have the spin (vector) ⊗ (spinor) of their indices. -/
structure CurrentSpinT (T : Theory) : Prop where
  J : ∀ (A B : SL2) γ b b', T.rot (A, B) (T.bi (fun μ => T.J μ γ) b b') =
    ∑ c, ∑ c', ∑ γ', ((A⁻¹).1 b c * (B⁻¹).1 b' c' * (A⁻¹).1 γ γ') • T.bi (fun μ => T.J μ γ') c c'
  Jb : ∀ (A B : SL2) γ b b', T.rot (A, B) (T.bi (fun μ => T.Jb μ γ) b b') =
    ∑ c, ∑ c', ∑ γ', ((A⁻¹).1 b c * (B⁻¹).1 b' c' * (B⁻¹).1 γ γ') • T.bi (fun μ => T.Jb μ γ') c c'

theorem CurrentSpinT.par (h : CurrentSpinT T) : (∀ μ γ, T.par (T.J μ γ) = -T.J μ γ) ∧ ∀ μ γ, T.par (T.Jb μ γ) = -T.Jb μ γ := by
  constructor
  · intro μ γ
    refine comp_eq (X := fun μ => T.par (T.J μ γ)) (Y := fun μ => -T.J μ γ) (fun b b' => ?_) μ
    have e := h.J (-1) (-1) γ b b'
    rw [GoT.inv_neg_one] at e
    simp only [Theory.bi, map_sum, map_smul] at e
    simp only [Theory.par, e, smul_neg, Finset.sum_neg_distrib]
    fin_cases γ <;> fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two]
  · intro μ γ
    refine comp_eq (X := fun μ => T.par (T.Jb μ γ)) (Y := fun μ => -T.Jb μ γ) (fun b b' => ?_) μ
    have e := h.Jb (-1) (-1) γ b b'
    rw [GoT.inv_neg_one] at e
    simp only [Theory.bi, map_sum, map_smul] at e
    simp only [Theory.par, e, smul_neg, Finset.sum_neg_distrib]
    fin_cases γ <;> fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two]

/-- `f ∘ R`. -/
def comp (R : E4 ≃ₗᵢ[ℝ] E4) (f : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.toContinuousLinearEquiv f

theorem comp_apply (R : E4 ≃ₗᵢ[ℝ] E4) (f : Test) (x) : comp R f x = f (R x) := rfl

theorem comp_support (R : E4 ≃ₗᵢ[ℝ] E4) (f : Test) : tsupport (comp R f) ⊆ R ⁻¹' tsupport f :=
  FieldNodes.tsupport_preimage _ R.continuous

theorem comp_compact (R : E4 ≃ₗᵢ[ℝ] E4) {f : Test} (h : HasCompactSupport f) : HasCompactSupport (comp R f) := by
  refine (h.isCompact.image R.symm.continuous).of_isClosed_subset (isClosed_tsupport _) fun x hx =>
    ⟨R x, comp_support R f hx, R.symm_apply_apply x⟩

theorem comp_disjoint (R : E4 ≃ₗᵢ[ℝ] E4) {f g : Test} (h : Disjoint (tsupport f) (tsupport g)) :
    Disjoint (tsupport (comp R f)) (tsupport (comp R g)) :=
  (h.preimage R).mono (comp_support R f) (comp_support R g)

theorem comp_partial (R : E4 ≃ₗᵢ[ℝ] E4) (f : Test) (μ : Fin 4) (x : E4) :
    partialT μ (comp R f) x = ∑ ν, (R (EuclideanSpace.single μ 1) ν : ℂ) * partialT ν f (R x) := by
  have e : fderiv ℝ (comp R f) x = (fderiv ℝ f (R x)).comp (R.toContinuousLinearEquiv : E4 →L[ℝ] E4) := by
    change fderiv ℝ ((f : E4 → ℂ) ∘ R.toContinuousLinearEquiv) x = _
    rw [ContinuousLinearEquiv.comp_right_fderiv]; rfl
  rw [Xi.partial_apply, e]
  change fderiv ℝ f (R x) (R (EuclideanSpace.single μ 1)) = _
  have d : R (EuclideanSpace.single μ 1) = ∑ ν, R (EuclideanSpace.single μ 1) ν • EuclideanSpace.single ν (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (R (EuclideanSpace.single μ 1))).symm
  conv_lhs => rw [d]
  rw [map_sum]
  exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, Xi.partial_apply, real_smul]

theorem rot_inv (A B : SL2) (V : T.L) : T.rot (A, B) (T.rot (A⁻¹, B⁻¹) V) = V := by
  rw [← Module.End.mul_apply, ← map_mul]; simp

section
variable {ω : Word T.L → ℂ} (L : Local T ω)
include L

theorem w_test_sum {ι : Type*} (s : Finset ι) (V : T.L) (c : ι → ℂ) (f : ι → Test) {l : Word T.L} (f₀ : Test)
    (h0 : SepA (f₀ :: tests l)) (sub : ∀ i, tsupport (f i) ⊆ tsupport f₀) :
    ω ((V, ∑ i ∈ s, c i • f i) :: l) = ∑ i ∈ s, c i * ω ((V, f i) :: l) := by
  classical
  have mono {f : Test} (h : tsupport f ⊆ tsupport f₀) : SepA (f :: tests l) := by
    obtain ⟨a, b, c⟩ := sepA_cons.1 h0
    exact sepA_cons.2 ⟨a.of_isClosed_subset (isClosed_tsupport _) h, fun g hg => (b g hg).mono_left h, c⟩
  have z : tsupport (0 : Test) ⊆ tsupport f₀ := by
    have : tsupport (0 : Test) = ∅ := tsupport_eq_empty_iff.2 rfl
    rw [this]; exact Set.empty_subset _
  have zero : ω ((V, (0 : Test)) :: l) = 0 := by
    have := L.rules.test [] l V 1 0 0 (mono z) (mono z)
    simp only [List.nil_append, smul_zero, add_zero, one_mul] at this
    linear_combination -this
  have key : tsupport (∑ i ∈ s, c i • f i : Test) ⊆ tsupport f₀ ∧
      ω ((V, ∑ i ∈ s, c i • f i) :: l) = ∑ i ∈ s, c i * ω ((V, f i) :: l) := by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨z, zero⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨(tsupport_sum _ _).trans (Set.union_subset ((closure_mono (support_const_smul_subset _ _)).trans (sub a)) ih.1), ?_⟩
      rw [← ih.2]
      exact L.rules.test [] l V (c a) (f a) _ (mono (sub a)) (mono ih.1)
  exact key.2

/-- **Covariance for unitary pairs.** The matrix `S` acts on the spinor index of the current. -/
theorem spin_unitary {J : Fin 4 → Fin 2 → T.L} {δ : Fin 2 → Module.End ℂ T.L} (w : ∀ γ, Ward T ω (fun μ => J μ γ) (δ γ))
    {A B : SL2} (hA : A.1 ∈ unitary M2) (hB : B.1 ∈ unitary M2) (S : M2)
    (hJ : ∀ γ b b', T.rot (A, B) (T.bi (fun μ => J μ γ) b b') =
      ∑ c, ∑ c', ∑ γ', ((A⁻¹).1 b c * (B⁻¹).1 b' c' * S γ γ') • T.bi (fun μ => J μ γ') c c') (γ V) :
    T.rot (A, B) (δ γ V) = ∑ γ', S γ γ' • δ γ' (T.rot (A, B) V) := by
  obtain ⟨R, hR⟩ := exists_rotation A B hA hB
  -- the rotated current in vector components
  have cur (ν) : ∑ μ, (R (EuclideanSpace.single μ 1) ν : ℂ) • T.rot (A, B) (J μ γ) = ∑ γ', S γ γ' • J ν γ' := by
    refine comp_eq (X := fun ν => ∑ μ, (R (EuclideanSpace.single μ 1) ν : ℂ) • T.rot (A, B) (J μ γ))
      (Y := fun ν => ∑ γ', S γ γ' • J ν γ') (fun a a' => ?_) ν
    have e1 (μ) : ∑ ν, (R (EuclideanSpace.single μ 1) ν : ℂ) * tm ν a a' = (A.1 * tm μ * B.1ᵀ) a a' := by
      have := congrFun (congrFun (hR (EuclideanSpace.single μ 1)) a) a'
      have e : euc (EuclideanSpace.single μ 1) = tm μ := by
        simp [euc, EuclideanSpace.single_apply]
      rw [e] at this
      rw [← this]; simp [euc, Matrix.sum_apply]
    have l1 : ∑ ν, tm ν a a' • ∑ μ, (R (EuclideanSpace.single μ 1) ν : ℂ) • T.rot (A, B) (J μ γ) =
        ∑ μ, (A.1 * tm μ * B.1ᵀ) a a' • T.rot (A, B) (J μ γ) := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← e1, Finset.sum_smul]
      exact Finset.sum_congr rfl fun ν _ => by rw [mul_comm]
    have l2 : ∑ μ, (A.1 * tm μ * B.1ᵀ) a a' • T.rot (A, B) (J μ γ) =
        ∑ b, ∑ b', (A.1 a b * B.1 a' b') • T.rot (A, B) (T.bi (fun μ => J μ γ) b b') := by
      have e (b b') : T.rot (A, B) (T.bi (fun μ => J μ γ) b b') = ∑ μ, tm μ b b' • T.rot (A, B) (J μ γ) := by
        simp only [Theory.bi, map_sum, map_smul]
      simp only [e, Matrix.mul_apply, Matrix.transpose_apply]
      generalize (fun μ => T.rot (A, B) (J μ γ)) = X at *
      simp only [Fin.sum_univ_two, Fin.sum_univ_four]
      module
    have iA : A.1 * (A⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have iB : B.1 * (B⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have kA (c) : ∑ b, A.1 a b * (A⁻¹).1 b c = if a = c then 1 else 0 := by
      rw [← Matrix.mul_apply, iA, Matrix.one_apply]
    have kB (c) : ∑ b, B.1 a' b * (B⁻¹).1 b c = if a' = c then 1 else 0 := by
      rw [← Matrix.mul_apply, iB, Matrix.one_apply]
    have l3 : ∑ b, ∑ b', (A.1 a b * B.1 a' b') • T.rot (A, B) (T.bi (fun μ => J μ γ) b b') =
        ∑ c, ∑ c', ((∑ b, A.1 a b * (A⁻¹).1 b c) * ∑ b', B.1 a' b' * (B⁻¹).1 b' c') •
          ∑ γ', S γ γ' • T.bi (fun μ => J μ γ') c c' := by
      simp only [hJ, Fin.sum_univ_two]; module
    rw [l1, l2, l3]
    simp only [kA, kB, Fin.sum_univ_two, Theory.bi, Fin.sum_univ_four]
    fin_cases a <;> fin_cases a' <;> simp <;> module
  refine ext L fun g l s => ?_
  replace s : SepA (g :: tests l) := s
  obtain ⟨F, c, d⟩ := cut_away s
  obtain ⟨cF, O, hO, sO, one⟩ := id c
  -- the word before the rotation
  let mv : T.L × Test → T.L × Test := fun p => (T.rot (A⁻¹, B⁻¹) p.1, comp R p.2)
  have ts (l : Word T.L) : tests (l.map mv) = (tests l).map (comp R) := by simp [tests, mv, Function.comp_def]
  have sepc {l : List Test} (h : SepA l) : SepA (l.map (comp R)) := by
    refine ⟨fun f hf => ?_, List.pairwise_map.2 (h.2.imp fun k => comp_disjoint R k)⟩
    obtain ⟨f, k, rfl⟩ := List.mem_map.1 hf
    exact comp_compact R (h.1 f k)
  have rel (l : Word T.L) : List.Forall₂ (fun p q : T.L × Test => q.1 = T.rot (A, B) p.1 ∧
      ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → q.2 x' = p.2 x) (l.map mv) l := by
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_same.2 fun p _ => ⟨(rot_inv A B p.1).symm, fun x x' h => ?_⟩
    rw [← hR] at h
    rw [euc_inj h]; rfl
  have s0 : SepA (comp R g :: tests (l.map mv)) := by rw [ts]; exact sepc (l := g :: tests l) s
  have c0 : Cut (comp R g) (comp R F) := ⟨comp_compact R cF, R ⁻¹' O, hO.preimage R.continuous,
    (comp_support R g).trans (Set.preimage_mono sO), fun x hx => one _ hx⟩
  have d0 : ∀ f ∈ tests (l.map mv), Disjoint (tsupport (comp R F)) (tsupport f) := fun f hf => by
    rw [ts] at hf
    obtain ⟨f, k, rfl⟩ := List.mem_map.1 hf
    exact comp_disjoint R (d f k)
  have h1 : ω ((T.rot (A, B) (δ γ V), g) :: l) = ω ((δ γ V, comp R g) :: l.map mv) :=
    L.rotate A B hA hB _ _ (List.Forall₂.cons ⟨rfl, fun x x' h => by rw [← hR] at h; rw [euc_inj h]; rfl⟩ (rel l)) s0
  rw [h1, ← w γ V (comp R g) (comp R F) (l.map mv) s0 c0.1 c0.2 d0]
  -- each term after the rotation
  have h2 (μ) : ω ((J μ γ, partialT μ (comp R F)) :: (V, comp R g) :: l.map mv) =
      ∑ ν, (R (EuclideanSpace.single μ 1) ν : ℂ) * ω ((T.rot (A, B) (J μ γ), partialT ν F) :: (T.rot (A, B) V, g) :: l) := by
    have sh (ν) : tsupport (partialT ν F) ⊆ tsupport F ∩ Oᶜ := fun x hx =>
      ⟨partial_support ν F hx, fun h => Set.disjoint_left.1 (partial_away hO one) hx h⟩
    let G : Test := ∑ ν, (R (EuclideanSpace.single μ 1) ν : ℂ) • partialT ν F
    have r1 : ω ((T.rot (A, B) (J μ γ), G) :: (T.rot (A, B) V, g) :: l) =
        ω ((J μ γ, partialT μ (comp R F)) :: (V, comp R g) :: l.map mv) := by
      refine L.rotate A B hA hB _ _ (List.Forall₂.cons ⟨rfl, fun x x' h => ?_⟩ (List.Forall₂.cons
        ⟨rfl, fun x x' h => by rw [← hR] at h; rw [euc_inj h]; rfl⟩ (rel l))) (sep_flux s0 c0 d0 μ)
      rw [← hR] at h
      rw [euc_inj h]
      change _ = partialT μ (comp R F) x
      rw [comp_partial]
      simp [G, Fin.sum_univ_four]
    rw [← r1]
    -- a function whose support contains the shells
    have sepν (ν) := sep_flux s c d ν
    have lin : ∀ (t : Finset (Fin 4)) (k : Fin 4 → ℂ),
        SepA ((∑ ν ∈ t, k ν • partialT ν F : Test) :: g :: tests l) ∧
        ω ((T.rot (A, B) (J μ γ), ∑ ν ∈ t, k ν • partialT ν F) :: (T.rot (A, B) V, g) :: l) =
          ∑ ν ∈ t, k ν * ω ((T.rot (A, B) (J μ γ), partialT ν F) :: (T.rot (A, B) V, g) :: l) := by
      classical
      intro t k
      have z : SepA ((0 : Test) :: g :: tests l) := by
        have : tsupport (0 : Test) = ∅ := tsupport_eq_empty_iff.2 rfl
        exact sepA_cons.2 ⟨HasCompactSupport.zero, fun f _ => by rw [this]; exact Set.empty_disjoint _, s⟩
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨by simpa using z, ?_⟩
        have := L.rules.test [] ((T.rot (A, B) V, g) :: l) (T.rot (A, B) (J μ γ)) 1 0 0 z z
        simp only [List.nil_append, smul_zero, add_zero, one_mul] at this
        simp only [Finset.sum_empty]
        linear_combination -this
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        constructor
        · obtain ⟨a1, a2, a3⟩ := sepA_cons.1 (sepν a)
          obtain ⟨b1, b2, -⟩ := sepA_cons.1 ih.1
          have u := (tsupport_sum (k a • partialT a F) (∑ ν ∈ t, k ν • partialT ν F)).trans
            (Set.union_subset_union_left _ (closure_mono (support_const_smul_subset (k a) (partialT a F : E4 → ℂ))))
          exact sepA_cons.2 ⟨(a1.isCompact.union b1.isCompact).of_isClosed_subset (isClosed_tsupport _) u,
            fun f hf => ((a2 f hf).union_left (b2 f hf)).mono_left u, a3⟩
        · rw [← ih.2]
          exact L.rules.test [] ((T.rot (A, B) V, g) :: l) _ (k a) (partialT a F) _ (sepν a) ih.1
    exact (lin Finset.univ _).2
  simp only [h2]
  rw [Finset.sum_comm, w_sum L _ _ s]
  have h3 (ν) : ∑ μ, (R (EuclideanSpace.single μ 1) ν : ℂ) * ω ((T.rot (A, B) (J μ γ), partialT ν F) :: (T.rot (A, B) V, g) :: l) =
      ∑ γ', S γ γ' * ω ((J ν γ', partialT ν F) :: (T.rot (A, B) V, g) :: l) := by
    have q := sep_flux s c d ν
    have a := w_sum L Finset.univ (fun μ => (R (EuclideanSpace.single μ 1) ν : ℂ) • T.rot (A, B) (J μ γ)) (l := (T.rot (A, B) V, g) :: l) q
    have b := w_sum L Finset.univ (fun γ' => S γ γ' • J ν γ') (l := (T.rot (A, B) V, g) :: l) q
    rw [cur, b] at a
    simp only [w_smul L _ (l := (T.rot (A, B) V, g) :: l) q] at a
    exact a.symm
  simp only [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ' _ => ?_
  rw [w_smul L _ s, ← w γ' _ g F l s c.1 c.2 d, Finset.mul_sum]

end

/-- A covariance for unitary pairs holds for all pairs. -/
theorem spin_all (hr : LabelRotations T) {δ : Fin 2 → Module.End ℂ T.L} (b : Bool)
    (h : ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ γ V,
      T.rot (A, B) (δ γ V) = ∑ γ', ((if b then A else B)⁻¹).1 γ γ' • δ γ' (T.rot (A, B) V)) (A B γ V) :
    T.rot (A, B) (δ γ V) = ∑ γ', ((if b then A else B)⁻¹).1 γ γ' • δ γ' (T.rot (A, B) V) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  obtain ⟨p, hp⟩ := hr.rot_poly (δ γ V) ℓ
  choose q hq using fun γ' => hr.rot_poly V (ℓ ∘ₗ δ γ')
  let e : Fin 2 → MvPolynomial (Bool × Fin 2 × Fin 2) ℂ := fun γ' =>
    if γ = γ' then MvPolynomial.X (b, γ + 1, γ + 1) else -MvPolynomial.X (b, γ, γ')
  have he (A B : SL2) (γ') : (e γ').eval (GoT.entries A B) = ((if b then A else B)⁻¹).1 γ γ' := by
    cases b <;> fin_cases γ <;> fin_cases γ' <;>
      simp [e, GoT.entries, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have val (A B : SL2) : (p - ∑ γ', e γ' * q γ').eval (GoT.entries A B) =
      ℓ (T.rot (A, B) (δ γ V) - ∑ γ', ((if b then A else B)⁻¹).1 γ γ' • δ γ' (T.rot (A, B) V)) := by
    simp only [map_sub, map_sum, map_mul, he, map_smul, smul_eq_mul]
    rw [hp]
    have (γ') := hq γ' A B
    simp only [LinearMap.comp_apply] at this
    simp only [this]; rfl
  rw [← val]
  refine WardProof.UnitaryDense _ (fun A B hA hB => ?_) A B
  rw [val, h A B hA hB, sub_self, map_zero]

/-- **The charges on labels are spinors.** -/
theorem chargeSpin {ω : Word T.L → ℂ} (L : Local T ω) (hr : LabelRotations T) (cs : CurrentSpinT T)
    (w : ∀ α, Ward T ω (fun μ => T.J μ α) (T.δ α) ∧ Ward T ω (fun μ => T.Jb μ α) (T.δb α)) : Charges.ChargeSpinT T where
  spin A B α V := by
    simpa using spin_all hr true (fun A B hA hB γ V => by
      simpa using spin_unitary L (fun γ => (w γ).1) hA hB (A⁻¹).1 (cs.J A B) γ V) A B α V
  spinb A B α V := by
    simpa using spin_all hr false (fun A B hA hB γ V => by
      simpa using spin_unitary L (fun γ => (w γ).2) hA hB (B⁻¹).1 (cs.Jb A B) γ V) A B α V

end LatticeDag.WardLabels
