import CoreEnergy
import LatticeGap.Nodes
import LatticeDag.Recover
import LatticeGap.Checks.Sector
import LatticeGap.Checks.Tube
import XuGap.ActualProjectionCut

/-! # The nodes `Disintegration`, `SectorExpansion`, `SectorContinuation`

Leaves of `Disintegration`: `LorentzFixed`, `CentralMeasure`, `SectorFibres`, `SectorCharges`, `SectorVacuum`.
Leaves of `SectorExpansion`: `Localization`, `ProductsConverge`, `FieldAtPoint`, `LimitFormBounded`.
Leaves of `SectorContinuation`: `JointSmearing`, `ProductsDense`, `TubeFunction`. Uniqueness in the tube (Lemma 6 of SECTORS.md) is
proved in `LatticeGap/Checks/Tube.lean`.

Proved here: the glue `disintegration_of_leaves`, `sectorExpansion_of_leaves`, `sectorContinuation_of_leaves`; locality and the stress
charge pass from the mixture to almost every sector; the charges are zero on every vacuum; Lemmas 1 and 3 of SECTORS.md.

SECTORS.md is `n1/research/lattice_gap_statement_20261229/SECTORS.md`, blob 01a31e373a4b1524fb78dede221f0446bf372475.
OA Schedule sectors is `n1/research/overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md`,
blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de.
Review 3 is `.local/lat/review/gemini3/REPORT.md`, section A2: a proof of `Disintegration` on paper for an arbitrary `Theory`, written by an AI
and read once. It is not a published source. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap

namespace LatticeDag.Sectors

/-! ## Words of fields in the mixture and in a sector -/

/-- Finite combinations of words. -/
abbrev Combo (T : Theory) := List (T.L × Test) →₀ ℂ

/-- The mixture as a sector. -/
@[reducible] def whole (T : Theory) : Sector T :=
  { H := T.H, normed := T.normed, inner := T.inner, complete := T.complete, U := T.U, Ω := T.Ω,
    field := T.field, Q := T.Q, Qb := T.Qb }

/-- Combinations with compactly supported test functions. -/
def cpt (T : Theory) : Submodule ℂ (Combo T) :=
  Finsupp.supported ℂ ℂ {l | ∀ p ∈ l, HasCompactSupport p.2}

section words

variable {T : Theory} (F : Sector T)

def word (l : List (T.L × Test)) : F.U.smooth := (l.map fun p => F.field p.1 p.2).prod F.Ω

/-- The vector of a combination. -/
def vec : Combo T →ₗ[ℂ] F.U.smooth := Finsupp.linearCombination ℂ (word F)

/-- One more field on the left. -/
def op (V : T.L) (h : Test) : Combo T →ₗ[ℂ] Combo T := Finsupp.lmapDomain ℂ ℂ (List.cons (V, h))

theorem vec_single (l : List (T.L × Test)) (c : ℂ) : vec F (Finsupp.single l c) = c • word F l :=
  Finsupp.linearCombination_single ..

theorem vec_op (V : T.L) (h : Test) (X : Combo T) : vec F (op V h X) = F.field V h (vec F X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y a b => simp only [map_add, a, b]
  | single l c =>
    rw [op, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, vec_single, vec_single, map_smul]
    simp [word]

theorem op_mem {V : T.L} {h : Test} (hh : HasCompactSupport h) {X : Combo T} (hX : X ∈ cpt T) :
    op V h X ∈ cpt T := by
  have : cpt T ≤ (cpt T).comap (op V h) := by
    rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _, Submodule.span_le,
      ← Finsupp.supported_eq_span_single]
    rintro _ ⟨l, hl, rfl⟩
    change op V h (Finsupp.single l 1) ∈ cpt T
    rw [op, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    refine Finsupp.single_mem_supported ℂ _ ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    exacts [hh, hl p hp]
  exact this hX

/-- The adjoint word. -/
def adj (T : Theory) (l : List (T.L × Test)) : List (T.L × Test) :=
  (l.map fun p => (T.star p.1, Deriv.cj p.2)).reverse

theorem adj_cpt {l : List (T.L × Test)} (h : ∀ p ∈ l, HasCompactSupport p.2) :
    ∀ p ∈ adj T l, HasCompactSupport p.2 := by
  intro p hp
  simp only [adj, List.mem_reverse, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (h q hq).comp_left (g := conj) (map_zero _)

theorem inner_word (hF : Fields F.theory) (l l' : List (T.L × Test)) :
    ⟪(word F l' : F.H), (word F l : F.H)⟫_ℂ = vev F.theory (adj T l' ++ l) := by
  have key (w : F.U.smooth) : ⟪(word F l' : F.H), (w : F.H)⟫_ℂ =
      ⟪(F.Ω : F.H), (((adj T l').map fun p => F.field p.1 p.2).prod w : F.H)⟫_ℂ := by
    induction l' generalizing w with
    | nil => simp [word, adj]
    | cons p l' ih =>
      have := adjoint_left hF p.1 p.2 (Deriv.cj p.2) (fun x => rfl) (word F l') w
      have e : word F (p :: l') = F.field p.1 p.2 (word F l') := by simp [word]
      rw [e]
      refine this.trans ((ih _).trans ?_)
      simp [adj]
  rw [key]
  simp [vev, word]

theorem inner_vec (X Y : Combo T) : ⟪(vec F Y : F.H), (vec F X : F.H)⟫_ℂ =
    ∑ l ∈ X.support, ∑ l' ∈ Y.support, (conj (Y l') * X l) * ⟪(word F l' : F.H), (word F l : F.H)⟫_ℂ := by
  simp only [vec, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  ring

end words

variable {T : Theory} {D : Decomposition T}

instance : IsProbabilityMeasure D.μ := D.prob

/-- The expectation values average. -/
def Averages (D : Decomposition T) : Prop :=
  ∀ l : List (T.L × Test), (∀ q ∈ l, HasCompactSupport q.2) →
    Integrable (fun a => vev (D.F a).theory l) D.μ ∧ ∫ a, vev (D.F a).theory l ∂D.μ = vev T l

/-- SECTORS.md (1): scalar products of words average. -/
theorem average (hT : Fields T) (hD : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) {X Y : Combo T} (hX : X ∈ cpt T) (hY : Y ∈ cpt T) :
    Integrable (fun a => ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ) D.μ ∧
    ∫ a, ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ ∂D.μ =
      ⟪(vec (whole T) Y : (whole T).H), (vec (whole T) X : (whole T).H)⟫_ℂ := by
  have c {l l'} (hl : l ∈ X.support) (hl' : l' ∈ Y.support) :
      ∀ q ∈ adj T l' ++ l, HasCompactSupport q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    exacts [adj_cpt (fun p hp => hY hl' p hp) q h, hX hl q h]
  have e : (fun a => ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ) =ᵐ[D.μ]
      fun a => ∑ l ∈ X.support, ∑ l' ∈ Y.support, (conj (Y l') * X l) * vev (D.F a).theory (adj T l' ++ l) := by
    filter_upwards [hF] with a ha
    rw [inner_vec]
    simp only [inner_word (D.F a) ha]
  have i : ∀ l ∈ X.support, ∀ l' ∈ Y.support, Integrable (fun a =>
      (conj (Y l') * X l) * vev (D.F a).theory (adj T l' ++ l)) D.μ := fun l hl l' hl' =>
    (hD _ (c hl hl')).1.const_mul _
  refine ⟨(integrable_finsetSum _ fun l hl => integrable_finsetSum _ fun l' hl' => i l hl l' hl').congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_finsetSum _ fun l hl => integrable_finsetSum _ fun l' hl' => i l hl l' hl',
    inner_vec]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integral_finsetSum _ (i l hl)]
  refine Finset.sum_congr rfl fun l' hl' => ?_
  rw [integral_const_mul, (hD _ (c hl hl')).2, inner_word (whole T) hT]

/-- SECTORS.md (2). -/
theorem average_sq (hT : Fields T) (hD : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory)
    {X : Combo T} (hX : X ∈ cpt T) :
    Integrable (fun a => ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2) D.μ ∧
    ∫ a, ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2 ∂D.μ = ‖(vec (whole T) X : (whole T).H)‖ ^ 2 := by
  obtain ⟨i, e⟩ := average hT hD hF hX hX
  have n (G : Sector T) (v : G.H) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp only [n] at i e
  have := n (whole T) (vec (whole T) X)
  refine ⟨by simpa only [RCLike.re_to_complex, ofReal_re] using i.re, ?_⟩
  rw [integral_complex_ofReal] at e
  have e' := e.trans this
  exact_mod_cast e'

/-- `Φ` is the product of the smeared fields `V`, as one map of a test function of all points. -/
def IsSmearing (T : Theory) {k : ℕ} (V : Fin k → T.L) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H) : Prop :=
  ∀ (f : Fin k → Test) (P : 𝓢(Fin k → E4, ℂ)), (∀ x, P x = ∏ j, f j (x j)) →
    Φ P = ((List.ofFn fun j => T.field (V j) (f j)).prod T.Ω : T.H)

/-- **Leaf.** The function in the tube, and its integral over Euclidean points as the value of the distribution on a test function
`Ψ f` that depends on `f` only and not on the theory. Paper: SECTORS.md §4.1 and Lemma 5. Owner: nobody.
Closest: `GoT.Lorentz` and the point fields of `GoT`, which treat one theory with one vacuum and no function in the tube. -/
def TubeFunction : Prop :=
  ∀ k, ∃ Ψ : (Fin k → Test) → 𝓢(Fin k → E4, ℂ), ∀ T : Theory, Fields T → T.U.SpectrumIn forwardCone →
    ∀ (V : Fin k → T.L) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H), IsSmearing T V Φ → ∃ G, Continues T V G ∧
      ∀ f, TimeOrdered f → ∫ x, G (euclid x) * ∏ j, f j (x j) = ⟪(T.Ω : T.H), Φ (Ψ f)⟫_ℂ

/-- Countably many words are dense in each energy norm of each sector. [SECTORS.md, Lemma 3]
Proved below: `countableWords`. -/
def CountableWords : Prop :=
  ∀ T : Theory, LabelSpaces T → ∃ A : Set (Combo T), A.Countable ∧ A ⊆ cpt T ∧
    ∀ F : Sector T, Fields F.theory → ∀ (v : F.U.smooth) (k : ℕ), ∀ s > 0,
      ∃ X ∈ A, ‖(F.U.energy k (v - vec F X) : F.H)‖ < s

theorem den : GoT.Stmt.EnergyDense := GoT.Proof.EnergyDense GoT.Proof.SymbolBound

section one

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : PoincareRep H}

theorem energy_mono (sp : U.SpectrumIn forwardCone) {k m : ℕ} (h : k ≤ m) (v : U.smooth) :
    ‖(U.energy k v : H)‖ ≤ ‖(U.energy m v : H)‖ := by
  induction h with
  | refl => exact le_rfl
  | @step m' _ ih =>
    refine ih.trans ?_
    rw [Point.energy_succ]
    have := Point.gain U (E := 0) (U.energy m' v)
      (by simpa using (den H U sp).2.1 (U.energy m' v))
    simpa using this

end one

section

open scoped LineDeriv

/-! ## Energy powers of words (Lemma 1) -/

section gen

variable {T : Theory}

/-- `[gen_e, φ_V(h)] = -φ_V(∂_e h)`. `Deriv.gen_field` with its proof, from fewer clauses. -/
theorem gen_field (h : Fields T) (e : E4) (V : T.L) (f : Test) :
    T.U.gen e * T.field V f - T.field V f * T.U.gen e = -T.field V (∂_{e} f) := by
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  let L : Test →ₗ[ℂ] T.H :=
    T.U.smooth.subtype ∘ₗ (LinearMap.applyₗ w) ∘ₗ T.field (T.star V)
  have hL (g) : L g = (T.field (T.star V) g w : T.H) := rfl
  obtain ⟨N, hN⟩ := h.field_bound (T.star V)
  obtain ⟨C, S, b⟩ := hN 0
  have dA := Deriv.hasDerivAt_tr L S (C * ‖(T.U.energy (0 + N) w : T.H)‖) (fun g => by
    have := b g w
    rw [show T.U.energy 0 = 1 from pow_zero _] at this
    rw [hL]
    refine this.trans (le_of_eq (by ring))) (Deriv.cj f) e
  have dB := Deriv.orbit_deriv v e
  have d1 := dA.inner ℂ dB
  have d2 := (hasDerivAt_const (0 : ℝ) (w : T.H)).inner ℂ (Deriv.orbit_deriv (T.field V f v) e)
  have eq : (fun r : ℝ => ⟪L (Deriv.tr (r • e) (Deriv.cj f)), T.U.trans (r • e) (v : T.H)⟫_ℂ) =
      fun r : ℝ => ⟪(w : T.H), T.U.trans (r • e) (T.field V f v : T.H)⟫_ℂ := by
    funext r
    rw [h.field_trans V (r • e) f (Deriv.tr (r • e) f) (fun y => by simp) v,
      h.field_star V _ (Deriv.tr (r • e) (Deriv.cj f)) (fun x => rfl)]
    rfl
  rw [eq] at d1
  have k := d2.unique d1
  have t0 : T.U.trans ((0 : ℝ) • e) (v : T.H) = v := by rw [zero_smul, Move.trans_zero]
  rw [t0, zero_smul, Deriv.tr_zero, inner_zero_left,
    add_zero, inner_neg_left, hL, hL, Deriv.ld_cj, ← h.field_star V f (Deriv.cj f) (Deriv.cj_apply f),
    ← h.field_star V _ (Deriv.cj (∂_{e} f)) (Deriv.cj_apply _)] at k
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply, Submodule.coe_sub,
    Submodule.coe_neg, inner_sub_right, inner_neg_right]
  rw [k]
  ring

/-- The factor in front of the generator in `P μ`. -/
def pc (μ : Fin 4) : ℂ := if μ = 0 then -I else I

theorem momentum_eq (μ : Fin 4) : T.U.P μ = pc μ • T.U.gen (EuclideanSpace.single μ 1) := rfl

theorem momentum_field (h : Fields T) (μ : Fin 4) (V : T.L) (f : Test) :
    T.U.P μ * T.field V f - T.field V f * T.U.P μ = T.field V (-(pc μ) • ∂_{EuclideanSpace.single μ (1 : ℝ)} f) := by
  have := gen_field h (EuclideanSpace.single μ 1) V f
  refine LinearMap.ext fun v => ?_
  have k := LinearMap.congr_fun this v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply] at k
  simp only [momentum_eq, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul]
  rw [← smul_sub (pc μ), k, neg_smul, smul_neg]

theorem momentum_vacuum (h : Fields T) (μ : Fin 4) : T.U.P μ T.Ω = 0 := by
  have : T.U.gen (EuclideanSpace.single μ 1) T.Ω = 0 := by
    apply Subtype.ext
    change fderiv ℝ (fun x => T.U.trans x (T.Ω : T.H)) 0 _ = 0
    simp only [h.vacuum_trans]
    simp
  rw [momentum_eq, LinearMap.smul_apply, this, smul_zero]

end gen

/-! ## Test functions -/

section tests

instance : (𝓝 (0 : Test)).IsCountablyGenerated := inferInstance

instance : (uniformity Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated

instance : TopologicalSpace.PseudoMetrizableSpace Test := UniformSpace.pseudoMetrizableSpace

theorem sup_continuous (s : Finset (ℕ × ℕ)) : Continuous fun f : Test => s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : Test => (0 : ℝ))
  | insert i s _ ih =>
    simp only [Finset.sup_insert, Seminorm.sup_apply]
    exact ((schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm i).max ih

/-- Cut off a test function. The support gets smaller. (Merged: `XuGap.actualProjectionCut`.) -/
theorem exists_cut (f : Test) : ∃ u : ℕ → Test, (∀ n, HasCompactSupport (u n)) ∧ (∀ n, tsupport (u n) ⊆ tsupport f) ∧
    Tendsto u atTop (𝓝 f) := by
  let P : E4 →L[ℝ] E4 := ContinuousLinearMap.id ℝ E4
  refine ⟨fun n => XuGap.actualProjectionCut P n f, fun n => ?_, fun n => ?_, XuGap.actualProjectionCut_tendsto P f⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) (2 * ((n : ℝ) + 1) * (1 + ‖P‖))) fun x hx => ?_
    exact Metric.ball_subset_closedBall (XuGap.actualProjectionCut_support P n f hx).2
  · exact closure_mono fun x hx => (XuGap.actualProjectionCut_support P n f hx).1

end tests

end

section

open Filter Topology Function SchwartzMap

/-- Same as `LatticeDag.separable` of `LatticeDag/Compact.lean`, which needs the lattice objects. -/
theorem separable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : ℝ) (D : Set 𝓢(E, ℂ)) (hD : ∀ f ∈ D, tsupport f ⊆ Metric.closedBall 0 ρ) :
    ∃ T ⊆ D, T.Countable ∧ ∀ s : Finset (ℕ × ℕ), ∀ f ∈ D, ∀ δ > 0, ∃ t ∈ T,
      s.sup (schwartzSeminormFamily ℂ E ℂ) (f - t) < δ := by
  classical
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  let K : Set E := Metric.closedBall 0 ρ
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  haveI hfin : ∀ n : ℕ, FiniteDimensional ℝ (E [×n]→L[ℝ] ℂ) := fun n =>
    Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear :
      (E [×n]→L[ℝ] ℂ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => E) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  haveI : ∀ n : ℕ, ProperSpace (E [×n]→L[ℝ] ℂ) := fun n => FiniteDimensional.proper ℝ _
  haveI : ∀ n : ℕ, SecondCountableTopology (E [×n]→L[ℝ] ℂ) := fun n => inferInstance
  let Φ : D → ∀ n : ℕ, C(K, E [×n]→L[ℝ] ℂ) := fun f n =>
    ⟨fun x => iteratedFDeriv ℝ n f.1 x,
      ((f.1.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_subtype_val⟩
  letI : TopologicalSpace D := TopologicalSpace.induced Φ inferInstance
  haveI : SecondCountableTopology D := TopologicalSpace.secondCountableTopology_induced _ _ Φ
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense D
  refine ⟨Subtype.val '' T, fun _ ⟨t, _, h⟩ => h ▸ t.2, hTc.image _, fun s f hf δ hδ => ?_⟩
  have hΦ : Continuous Φ := continuous_induced_dom
  -- a common size
  obtain ⟨R, hR, hRb⟩ : ∃ R : ℝ, 0 < R ∧ ∀ q ∈ s, (max ρ 0) ^ q.1 ≤ R := by
    refine ⟨1 + ∑ q ∈ s, (max ρ 0) ^ q.1, by positivity, fun q hq => ?_⟩
    have := Finset.single_le_sum (f := fun q : ℕ × ℕ => (max ρ 0) ^ q.1) (fun q _ => by positivity) hq
    linarith
  have ho : ∀ q ∈ s, {t : D | dist (Φ t q.2) (Φ ⟨f, hf⟩ q.2) < δ / 2 / R} ∈ 𝓝 (⟨f, hf⟩ : D) := by
    intro q _
    have h1 : Continuous fun t : D => Φ t q.2 := (continuous_apply q.2).comp hΦ
    exact (h1.dist continuous_const).continuousAt.eventually_lt continuousAt_const
      (by rw [dist_self]; positivity)
  have hn := (Finset.iInter_mem_sets s).2 ho
  obtain ⟨t, ht, htT⟩ := mem_closure_iff_nhds.1 (hTd ⟨f, hf⟩) _ hn
  refine ⟨t.1, ⟨t, htT, rfl⟩, ?_⟩
  refine lt_of_le_of_lt (Seminorm.finset_sup_apply_le (a := δ / 2) (by positivity) fun q hq => ?_) (half_lt_self hδ)
  have hq' : dist (Φ t q.2) (Φ ⟨f, hf⟩ q.2) < δ / 2 / R := by
    have := Set.mem_iInter₂.1 ht q hq
    exact this
  refine SchwartzMap.seminorm_le_bound ℂ q.1 q.2 (f - t.1) (by positivity) fun x => ?_
  have hsub : iteratedFDeriv ℝ q.2 (f - t.1) x = iteratedFDeriv ℝ q.2 f x - iteratedFDeriv ℝ q.2 t.1 x := by
    have h1 : ((f - t.1 : 𝓢(E, ℂ)) : E → ℂ) = (f : E → ℂ) + (-(t.1 : E → ℂ)) := by
      funext y; exact sub_eq_add_neg _ _
    have h2 : iteratedFDeriv ℝ q.2 (-(t.1 : E → ℂ)) x = - iteratedFDeriv ℝ q.2 t.1 x := iteratedFDeriv_neg_apply
    have h3 : ContDiff ℝ q.2 (-(t.1 : E → ℂ)) := (t.1.smooth _).neg
    rw [h1, iteratedFDeriv_add_apply ((f.smooth _).contDiffAt) h3.contDiffAt, h2, sub_eq_add_neg]
  by_cases hx : x ∈ K
  · have h3 : ‖iteratedFDeriv ℝ q.2 (f - t.1) x‖ ≤ δ / 2 / R := by
      rw [hsub, ← dist_eq_norm, dist_comm]
      exact (ContinuousMap.dist_apply_le_dist (f := Φ t q.2) (g := Φ ⟨f, hf⟩ q.2) ⟨x, hx⟩).trans hq'.le
    have h4 : ‖x‖ ^ q.1 ≤ R := (pow_le_pow_left₀ (norm_nonneg _)
      ((mem_closedBall_zero_iff.1 hx).trans (le_max_left _ _)) _).trans (hRb q hq)
    calc _ ≤ R * (δ / 2 / R) := mul_le_mul h4 h3 (norm_nonneg _) hR.le
      _ = δ / 2 := by field_simp
  · have z : ∀ g ∈ D, iteratedFDeriv ℝ q.2 g x = 0 := fun g hg => by
      by_contra h0
      exact hx (hD g hg (support_iteratedFDeriv_subset (𝕜 := ℝ) q.2 (mem_support.2 h0)))
    rw [hsub, z f hf, z t.1 t.2]
    simp; positivity

end

theorem dense_part {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] {S : Set X}
    (h : TopologicalSpace.IsSeparable S) : ∃ A ⊆ S, A.Countable ∧ S ⊆ closure A := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  haveI := h.separableSpace
  obtain ⟨t, ct, dt⟩ := TopologicalSpace.exists_countable_dense S
  exact ⟨(↑) '' t, Subtype.coe_image_subset S t, ct.image _, fun x hx => closure_subtype.mp (dt ⟨x, hx⟩)⟩

theorem compact_separable : TopologicalSpace.IsSeparable {f : Test | HasCompactSupport f} := by
  have one (n : ℕ) : TopologicalSpace.IsSeparable {f : Test | tsupport f ⊆ Metric.closedBall 0 n} := by
    obtain ⟨A, -, cA, h⟩ := separable (E := E4) n {f | tsupport f ⊆ Metric.closedBall 0 n} fun f hf => hf
    refine ⟨A, cA, fun f hf => ?_⟩
    rw [mem_closure_iff_nhds_basis ((schwartz_withSeminorms ℂ E4 ℂ).hasBasis_ball (x := f))]
    rintro ⟨s, r⟩ hr
    obtain ⟨t, ht, b⟩ := h s f hf r hr
    refine ⟨t, ht, ?_⟩
    rw [Seminorm.mem_ball, map_sub_rev]
    exact b
  refine (TopologicalSpace.isSeparable_iUnion.mpr one).mono fun f hf => ?_
  obtain ⟨R, hR⟩ := (IsCompact.isBounded hf).subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact Set.mem_iUnion.mpr ⟨n, hR.trans (Metric.closedBall_subset_closedBall hn)⟩

/-! ## Fields are continuous in the test function -/

section cont

variable {T : Theory}

theorem field_le' (hT : Fields T) (V : T.L) (k : ℕ) : ∃ (N : ℕ) (q : Test → ℝ), Continuous q ∧ (∀ f, 0 ≤ q f) ∧ q 0 = 0 ∧
    ∀ h v, ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤ q h * ‖(T.U.energy N v : T.H)‖ := by
  obtain ⟨N, hN⟩ := hT.field_bound V
  obtain ⟨C, s, b⟩ := hN k
  refine ⟨k + N, fun f => |C| * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f, continuous_const.mul (sup_continuous s),
    fun f => mul_nonneg (abs_nonneg _) (apply_nonneg _ _), by simp, fun h v => (b h v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _)) (norm_nonneg _)

theorem field_cont (hT : Fields T) (V : T.L) (k : ℕ) (v : T.U.smooth) :
    Continuous fun h => (T.U.energy k (T.field V h v) : T.H) := by
  obtain ⟨N, q, cq, -, q0, b⟩ := field_le' hT V k
  refine continuous_iff_continuousAt.mpr fun f => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have : Tendsto (fun h => q (h - f) * ‖(T.U.energy N v : T.H)‖) (𝓝 f) (𝓝 0) := by
    have c : Continuous fun h => q (h - f) * ‖(T.U.energy N v : T.H)‖ :=
      (cq.comp (continuous_id.sub continuous_const)).mul continuous_const
    have := c.tendsto f
    simpa [q0] using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) this
  refine le_trans (le_of_eq ?_) (b (h - f) v)
  rw [map_sub, LinearMap.sub_apply, map_sub, Submodule.coe_sub]

theorem pair_cont (hT : Fields T) (V W : T.L) (v : T.U.smooth) :
    Continuous fun p : Test × Test => (T.field V p.1 (T.field W p.2 v) : T.H) := by
  obtain ⟨N, q, cq, qn, q0, b⟩ := field_le' hT V 0
  have b (h v) : ‖(T.field V h v : T.H)‖ ≤ q h * ‖(T.U.energy N v : T.H)‖ := by
    have := b h v
    rwa [Point.energy_zero] at this
  have cW := field_cont hT W N v
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have t : Tendsto (fun r : Test × Test => q (r.1 - p.1) * ‖(T.U.energy N (T.field W r.2 v) : T.H)‖ +
      q p.1 * ‖(T.U.energy N (T.field W r.2 v) : T.H) - T.U.energy N (T.field W p.2 v)‖) (𝓝 p) (𝓝 0) := by
    have c : Continuous (fun r : Test × Test => q (r.1 - p.1) * ‖(T.U.energy N (T.field W r.2 v) : T.H)‖ +
      q p.1 * ‖(T.U.energy N (T.field W r.2 v) : T.H) - T.U.energy N (T.field W p.2 v)‖) :=
      ((cq.comp (continuous_fst.sub continuous_const)).mul (cW.comp continuous_snd).norm).add
        (continuous_const.mul ((cW.comp continuous_snd).sub continuous_const).norm)
    have := c.tendsto p
    simpa [q0] using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) t
  have e : (T.field V r.1 (T.field W r.2 v) : T.H) - T.field V p.1 (T.field W p.2 v) =
      T.field V (r.1 - p.1) (T.field W r.2 v) + T.field V p.1 (T.field W r.2 v - T.field W p.2 v) := by
    simp only [map_sub, LinearMap.sub_apply, Submodule.coe_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (b _ _) ((b _ _).trans (le_of_eq ?_)))
  rw [map_sub, Submodule.coe_sub]

end cont

/-! ## Countably many words (Lemma 3) -/

inductive Code (β τ : Type) : Type
  | one : Code β τ
  | add : Code β τ → Code β τ → Code β τ
  | smul : ℕ → Code β τ → Code β τ
  | op : β → τ → Code β τ → Code β τ

deriving instance Countable for Code

theorem labels_span {T : Theory} (hL : LabelSpaces T) : ∃ B : Set T.L, B.Countable ∧ Submodule.span ℂ B = ⊤ := by
  have basis (n : ℕ) : ∃ B : Finset T.L, Submodule.span ℂ (B : Set T.L) = T.dim n := by
    have := hL.dim_finite n
    exact Module.Finite.iff_fg.mp this
  choose B hB using basis
  refine ⟨⋃ n, (B n : Set T.L), Set.countable_iUnion fun n => (B n).countable_toSet, ?_⟩
  refine eq_top_iff.mpr fun V _ => ?_
  obtain ⟨n, hn⟩ := hL.dim_top V
  rw [← hB n] at hn
  exact Submodule.span_mono (Set.subset_iUnion (fun n => (B n : Set T.L)) n) hn

/-- SECTORS.md, Lemma 3. -/
theorem countableWords : CountableWords := by
  intro T hL
  obtain ⟨B, cB, sB⟩ := labels_span hL
  obtain ⟨A, hA, cA, dA⟩ := dense_part compact_separable
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℂ
  have := cB.to_subtype
  have := cA.to_subtype
  let ev : Code B A → Combo T := fun c => Code.rec (Finsupp.single [] 1) (fun _ _ x y => x + y) (fun n _ x => u n • x)
    (fun b t _ x => op b.1 t.1 x) c
  refine ⟨Set.range ev, Set.countable_range ev, ?_, fun F hF v k s s0 => ?_⟩
  · rintro _ ⟨c, rfl⟩
    induction c with
    | one => exact Finsupp.single_mem_supported ℂ _ (by simp)
    | add _ _ x y => exact add_mem x y
    | smul n _ x => exact Submodule.smul_mem _ _ x
    | op b t _ x => exact op_mem (hA t.2) x
  let K : Submodule ℂ F.U.smooth :=
    { carrier := {v | ∀ k, ∀ s > 0, ∃ c, ‖(F.U.energy k (v - vec F (ev c)) : F.H)‖ < s}
      zero_mem' := fun k s s0 => by
        obtain ⟨c, hc⟩ := hu.exists_dist_lt 0 (ε := s / (‖(F.U.energy k F.Ω : F.H)‖ + 1)) (by positivity)
        refine ⟨.smul c .one, ?_⟩
        have e : vec F (ev (.smul c .one)) = u c • F.Ω := by
          change vec F (u c • Finsupp.single [] 1) = _
          rw [map_smul, vec_single, one_smul]; rfl
        rw [e, zero_sub, map_neg, map_smul, Submodule.coe_neg, norm_neg, Submodule.coe_smul, norm_smul]
        rw [dist_zero_left, lt_div_iff₀ (by positivity)] at hc
        nlinarith [norm_nonneg (u c)]
      add_mem' := fun {v w} hv hw k s s0 => by
        obtain ⟨c, hc⟩ := hv k (s / 2) (by positivity)
        obtain ⟨d, hd⟩ := hw k (s / 2) (by positivity)
        refine ⟨.add c d, ?_⟩
        have e : v + w - vec F (ev (.add c d)) = (v - vec F (ev c)) + (w - vec F (ev d)) := by
          change v + w - vec F (ev c + ev d) = _
          rw [map_add]; abel
        rw [e, map_add, Submodule.coe_add]
        linarith [norm_add_le (F.U.energy k (v - vec F (ev c)) : F.H) (F.U.energy k (w - vec F (ev d)))]
      smul_mem' := fun a v hv k s s0 => by
        obtain ⟨n, hn⟩ := hu.exists_dist_lt a (ε := s / 2 / (‖(F.U.energy k v : F.H)‖ + 1)) (by positivity)
        obtain ⟨c, hc⟩ := hv k (s / 2 / (‖u n‖ + 1)) (by positivity)
        refine ⟨.smul n c, ?_⟩
        have e : a • v - vec F (ev (.smul n c)) = (a - u n) • v + u n • (v - vec F (ev c)) := by
          change a • v - vec F (u n • ev c) = _
          rw [map_smul, sub_smul, smul_sub]; abel
        rw [e, map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul]
        rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hn
        rw [lt_div_iff₀ (by positivity)] at hc
        nlinarith [norm_nonneg (a - u n), norm_nonneg (u n), norm_nonneg (F.U.energy k (v - vec F (ev c)) : F.H)] }
  have Kop (V : T.L) (h : Test) (hh : HasCompactSupport h) (v) (hv : v ∈ K) : F.field V h v ∈ K := by
    have : V ∈ Submodule.span ℂ B := sB ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem K
    | add V W _ _ a b => rw [map_add]; exact add_mem a b
    | smul c V _ a => rw [map_smul]; exact Submodule.smul_mem K c a
    | mem b hb =>
      intro k s s0
      obtain ⟨N, q, cq, qn, q0, bd⟩ := field_le' hF b k
      have o : IsOpen {t | ‖(F.U.energy k (F.field b h v) : F.H) - F.U.energy k (F.field b t v)‖ < s / 2} :=
        isOpen_lt (continuous_const.sub (field_cont hF b k v)).norm continuous_const
      obtain ⟨t, ht, tA⟩ := mem_closure_iff.mp (dA hh) _ o (by simp [s0])
      obtain ⟨c, hc⟩ := hv N (s / 2 / (q t + 1)) (by have := qn t; positivity)
      refine ⟨.op ⟨b, hb⟩ ⟨t, tA⟩ c, ?_⟩
      have e : F.field b h v - vec F (ev (.op ⟨b, hb⟩ ⟨t, tA⟩ c)) =
          (F.field b h v - F.field b t v) + F.field b t (v - vec F (ev c)) := by
        change F.field b h v - vec F (op b t (ev c)) = _
        rw [vec_op, map_sub]; abel
      rw [e, map_add, map_sub, Submodule.coe_add, Submodule.coe_sub]
      refine (norm_add_le _ _).trans_lt ?_
      have := bd t (v - vec F (ev c))
      have qt := qn t
      rw [lt_div_iff₀ (by positivity)] at hc
      have ht : ‖(F.U.energy k (F.field b h v) : F.H) - F.U.energy k (F.field b t v)‖ < s / 2 := ht
      change ‖(F.U.energy k (F.field b t (v - vec F (ev c))) : F.H)‖ ≤ _ at this
      nlinarith [norm_nonneg (F.U.energy N (v - vec F (ev c)) : F.H)]
  have Kloc : F.theory.localVectors ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    induction l with
    | nil => exact fun k s s0 => ⟨.one, by
        have : vec F (ev .one) = F.Ω := by
          change vec F (Finsupp.single [] 1) = _
          rw [vec_single, one_smul]; rfl
        rw [this]; simpa using s0⟩
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons]
      exact Kop p.1 p.2 (hl p (List.mem_cons_self ..)) _ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  obtain ⟨w, hw, h1⟩ := hF.cyclic v k (s / 2) (by positivity)
  obtain ⟨c, hc⟩ := Kloc hw k (s / 2) (by positivity)
  refine ⟨ev c, ⟨c, rfl⟩, ?_⟩
  have e : v - vec F (ev c) = (v - w) + (w - vec F (ev c)) := by abel
  rw [e, map_add, Submodule.coe_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

section

open scoped LineDeriv

/-! ## Relations between fields pass from the mixture to almost every sector -/

variable {T : Theory} {D : Decomposition T}

theorem vanish (hT : Fields T) (ha : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) {X : Combo T}
    (hX : X ∈ cpt T) (h0 : vec (whole T) X = 0) : ∀ᵐ a ∂D.μ, vec (D.F a) X = 0 := by
  obtain ⟨i, e⟩ := average_sq hT ha hF hX
  rw [h0, Submodule.coe_zero, norm_zero, zero_pow two_ne_zero] at e
  have := (integral_eq_zero_iff_of_nonneg (fun a => by positivity) i).mp e
  filter_upwards [this] with a h
  exact Subtype.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h))

/-- A smooth vector operator that is zero on a dense set. -/
theorem zero_of_dense {F : Sector T} {A : Set (Combo T)} (hA : ∀ v k, ∀ s > 0, ∃ X ∈ A, ‖(F.U.energy k (v - vec F X) : F.H)‖ < s)
    (B : Module.End ℂ F.U.smooth) (C : ℝ) (N : ℕ) (C0 : 0 ≤ C) (b : ∀ v, ‖(B v : F.H)‖ ≤ C * ‖(F.U.energy N v : F.H)‖)
    (h : ∀ X ∈ A, B (vec F X) = 0) : B = 0 := by
  refine LinearMap.ext fun v => Subtype.ext (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun s s0 => ?_))
  obtain ⟨X, hX, hv⟩ := hA v N (s / (C + 1)) (by positivity)
  have e : B v = B (v - vec F X) := by rw [map_sub, h X hX, sub_zero]
  rw [e, zero_add]
  refine (b _).trans ?_
  rw [lt_div_iff₀ (by positivity)] at hv
  nlinarith [norm_nonneg (F.U.energy N (v - vec F X) : F.H)]

/-- `φ_V(f) φ_W(g) - ε φ_W(g) φ_V(f) - φ_W(e)`. -/
def comm (F : Sector T) (V W : T.L) (ε : ℂ) (f g e : Test) : Module.End ℂ F.U.smooth :=
  F.field V f * F.field W g - ε • (F.field W g * F.field V f) - F.field W e

theorem comm_apply (F : Sector T) (V W : T.L) (ε : ℂ) (f g e : Test) (v : F.U.smooth) :
    comm F V W ε f g e v = F.field V f (F.field W g v) - ε • F.field W g (F.field V f v) - F.field W e v := rfl

theorem comm_le {F : Sector T} (hF : Fields F.theory) (sp : F.U.SpectrumIn forwardCone) (V W : T.L) (ε : ℂ)
    (f g e : Test) : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ v, ‖(comm F V W ε f g e v : F.H)‖ ≤ C * ‖(F.U.energy M v : F.H)‖ := by
  have two (V W : T.L) (f g : Test) : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧
      ∀ v, ‖(F.field V f (F.field W g v) : F.H)‖ ≤ C * ‖(F.U.energy M v : F.H)‖ := by
    obtain ⟨N, q, -, qn, -, b⟩ := field_le' hF V 0
    obtain ⟨M, p, -, pn, -, b'⟩ := field_le' hF W N
    refine ⟨q f * p g, M, mul_nonneg (qn f) (pn g), fun v => ?_⟩
    have := b f (F.field W g v)
    rw [Point.energy_zero] at this
    refine this.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b' g v) (qn f)
  obtain ⟨C1, M1, h1, b1⟩ := two V W f g
  obtain ⟨C2, M2, h2, b2⟩ := two W V g f
  obtain ⟨M3, q, -, qn, -, b3⟩ := field_le' hF W 0
  refine ⟨C1 + ‖ε‖ * C2 + q e, max M1 (max M2 M3), by have := qn e; positivity, fun v => ?_⟩
  have m1 := energy_mono sp (le_max_left M1 (max M2 M3)) v
  have m2 := energy_mono sp ((le_max_left M2 M3).trans (le_max_right M1 _)) v
  have m3 := energy_mono sp ((le_max_right M2 M3).trans (le_max_right M1 _)) v
  have b3 := b3 e v
  rw [Point.energy_zero] at b3
  rw [comm_apply, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_smul]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, add_mul, add_mul, mul_assoc ‖ε‖]
  have := qn e
  exact add_le_add (add_le_add ((b1 v).trans (by gcongr))
    (mul_le_mul_of_nonneg_left ((b2 v).trans (by gcongr)) (norm_nonneg _))) (b3.trans (by gcongr))

/-- A relation that holds in the mixture for a set of pairs of test functions holds in almost every sector for
all these pairs at once. -/
theorem comm_descends (hL : LabelSpaces T) (hT : Fields T) (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (sp : ∀ᵐ a ∂D.μ, (D.F a).U.SpectrumIn forwardCone)
    (V W : T.L) (ε : ℂ) (L : Test → Test) (cL : Continuous L) (S : Set (Test × Test))
    (hS : ∀ p ∈ S, HasCompactSupport p.1 ∧ HasCompactSupport p.2 ∧ HasCompactSupport (L p.2))
    (h : ∀ p ∈ S, comm (whole T) V W ε p.1 p.2 (L p.2) = 0) :
    ∀ᵐ a ∂D.μ, ∀ p ∈ S, comm (D.F a) V W ε p.1 p.2 (L p.2) = 0 := by
  obtain ⟨A, cA, hA, dA⟩ := countableWords T hL
  have sS : S ⊆ {f : Test | HasCompactSupport f} ×ˢ {f : Test | HasCompactSupport f} :=
    fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
  obtain ⟨S', hS', cS, dS⟩ := dense_part ((compact_separable.prod compact_separable).mono sS)
  have := cA.to_subtype
  have := cS.to_subtype
  have all : ∀ᵐ a ∂D.μ, ∀ (p : S') (X : A), comm (D.F a) V W ε p.1.1 p.1.2 (L p.1.2) (vec (D.F a) X) = 0 := by
    simp only [ae_all_iff]
    intro p X
    obtain ⟨c1, c2, c3⟩ := hS p (hS' p.2)
    have e (F : Sector T) : vec F (op V p.1.1 (op W p.1.2 X) - ε • op W p.1.2 (op V p.1.1 X) - op W (L p.1.2) X) =
        comm F V W ε p.1.1 p.1.2 (L p.1.2) (vec F X) := by
      simp only [map_sub, map_smul, vec_op, comm_apply]
    filter_upwards [vanish hT ha hF (X := op V p.1.1 (op W p.1.2 X) - ε • op W p.1.2 (op V p.1.1 X) - op W (L p.1.2) X)
      (sub_mem (sub_mem (op_mem c1 (op_mem c2 (hA X.2))) (Submodule.smul_mem _ _ (op_mem c2 (op_mem c1 (hA X.2)))))
        (op_mem c3 (hA X.2))) (by rw [e, h p (hS' p.2)]; rfl)] with a z
    rw [← e]; exact z
  filter_upwards [all, hF, sp] with a z fa sa
  have one (p : S') : comm (D.F a) V W ε p.1.1 p.1.2 (L p.1.2) = 0 := by
    obtain ⟨C, M, C0, b⟩ := comm_le fa sa V W ε p.1.1 p.1.2 (L p.1.2)
    exact zero_of_dense (dA (D.F a) fa) _ C M C0 b fun X hX => z p ⟨X, hX⟩
  intro p hp
  refine LinearMap.ext fun v => Subtype.ext ?_
  have c : Continuous fun p : Test × Test => (comm (D.F a) V W ε p.1 p.2 (L p.2) v : (D.F a).H) := by
    have c1 := pair_cont fa V W v
    have c2 := (pair_cont fa W V v).comp continuous_swap
    have cs : Continuous fun p : Test × Test => L p.2 := cL.comp continuous_snd
    have c3 := (field_cont fa W 0 v).comp cs
    simp only [Point.energy_zero] at c3
    exact (c1.sub (c2.const_smul ε)).sub c3
  have cl : IsClosed {p : Test × Test | (comm (D.F a) V W ε p.1 p.2 (L p.2) v : (D.F a).H) = 0} :=
    isClosed_eq c continuous_const
  have sub : S' ⊆ {p : Test × Test | (comm (D.F a) V W ε p.1 p.2 (L p.2) v : (D.F a).H) = 0} := fun q hq => by
    change (comm (D.F a) V W ε q.1 q.2 (L q.2) v : (D.F a).H) = 0
    rw [one ⟨q, hq⟩]; rfl
  exact closure_minimal sub cl (dS hp)

/-! ## Locality in the sectors -/

theorem minus {F : Sector T} (A B : Module.End ℂ F.U.smooth) : A = (-1 : ℂ) • B ↔ A = -B := by
  have : (-1 : ℂ) • B = -B := LinearMap.ext fun v => by simp
  rw [this]

theorem even_part (V : T.L) (h : T.par V = V) (B : Set T.L) (hV : V ∈ Submodule.span ℂ B) :
    V ∈ Submodule.span ℂ ((fun b => (2 : ℂ)⁻¹ • (b + T.par b)) '' B) := by
  have : (2 : ℂ)⁻¹ • ((LinearMap.id : T.L →ₗ[ℂ] T.L) + T.par) V = V := by
    rw [LinearMap.add_apply, h, LinearMap.id_apply, ← two_smul ℂ, smul_smul]; norm_num
  rw [← this]
  have := Submodule.mem_map_of_mem (f := (2 : ℂ)⁻¹ • ((LinearMap.id : T.L →ₗ[ℂ] T.L) + T.par)) hV
  rw [Submodule.map_span] at this
  exact this

theorem odd_part (V : T.L) (h : T.par V = -V) (B : Set T.L) (hV : V ∈ Submodule.span ℂ B) :
    V ∈ Submodule.span ℂ ((fun b => (2 : ℂ)⁻¹ • (b - T.par b)) '' B) := by
  have : (2 : ℂ)⁻¹ • ((LinearMap.id : T.L →ₗ[ℂ] T.L) - T.par) V = V := by
    rw [LinearMap.sub_apply, h, LinearMap.id_apply, sub_neg_eq_add, ← two_smul ℂ, smul_smul]; norm_num
  rw [← this]
  have := Submodule.mem_map_of_mem (f := (2 : ℂ)⁻¹ • ((LinearMap.id : T.L →ₗ[ℂ] T.L) - T.par)) hV
  rw [Submodule.map_span] at this
  exact this

theorem par_par (V : T.L) : T.par (T.par V) = V := LinearMap.congr_fun (par_sq T) V

def near : Set (Test × Test) := {p | HasCompactSupport p.1 ∧ HasCompactSupport p.2 ∧ Spacelike p.1 p.2}

/-- Locality for compact supports and for two spanning sets of labels gives it for all. -/
theorem comm_all {F : Sector T} (hF : Fields F.theory) (ε : ℂ) {B C : Set T.L}
    (h : ∀ V ∈ B, ∀ W ∈ C, ∀ p ∈ near, comm F V W ε p.1 p.2 0 = 0) {V W : T.L} (hV : V ∈ Submodule.span ℂ B)
    (hW : W ∈ Submodule.span ℂ C) {f g : Test} (s : Spacelike f g) :
    F.field V f * F.field W g = ε • (F.field W g * F.field V f) := by
  have cp (V W : T.L) (f g : Test) : comm F V W ε f g 0 = 0 ↔ F.field V f * F.field W g = ε • (F.field W g * F.field V f) := by
    rw [comm, map_zero, sub_zero, sub_eq_zero]
  have base : ∀ p ∈ near, F.field V p.1 * F.field W p.2 = ε • (F.field W p.2 * F.field V p.1) := by
    intro p hp
    induction hV using Submodule.span_induction with
    | zero => simp
    | add V V' _ _ a b => rw [map_add, LinearMap.add_apply, add_mul, mul_add, a, b, smul_add]
    | smul c V _ a => rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, a, smul_comm]
    | mem V hV =>
      induction hW using Submodule.span_induction with
      | mem W hW => exact (cp V W _ _).mp (h V hV W hW p hp)
      | zero => simp
      | add W W' _ _ a b => rw [map_add, LinearMap.add_apply, add_mul, mul_add, a, b, smul_add]
      | smul c W _ a => rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, a, smul_comm]
  obtain ⟨u, cu, su, tu⟩ := exists_cut f
  obtain ⟨w, cw, sw, tw⟩ := exists_cut g
  refine LinearMap.ext fun v => Subtype.ext ?_
  have c1 := (pair_cont hF V W v).tendsto (f, g)
  have c2 := (((pair_cont hF W V v).comp continuous_swap).const_smul ε).tendsto (f, g)
  have t : Tendsto (fun n => (u n, w n)) atTop (𝓝 (f, g)) := tu.prodMk_nhds tw
  refine tendsto_nhds_unique (c1.comp t) ((c2.comp t).congr fun n => ?_)
  have := base (u n, w n) ⟨cu n, cw n, fun x hx y hy => s x (su n hx) y (sw n hy)⟩
  exact (congrArg Subtype.val (LinearMap.congr_fun this v)).symm

theorem locality_descends (hL : LabelSpaces T) (hT : Fields T) (loc : Locality T) (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (sp : ∀ᵐ a ∂D.μ, (D.F a).U.SpectrumIn forwardCone) :
    ∀ᵐ a ∂D.μ, Locality (D.F a).theory := by
  obtain ⟨B, cB, sB⟩ := labels_span hL
  have := cB.to_subtype
  let ev (b : T.L) : T.L := (2 : ℂ)⁻¹ • (b + T.par b)
  let od (b : T.L) : T.L := (2 : ℂ)⁻¹ • (b - T.par b)
  have hev (b) : T.par (ev b) = ev b := by simp only [ev, map_smul, map_add, par_par, add_comm]
  have hod (b) : T.par (od b) = -od b := by simp only [od, map_smul, map_sub, par_par, ← smul_neg, neg_sub]
  have mk (V W : T.L) (ε : ℂ) (h : ∀ p ∈ near, T.field V p.1 * T.field W p.2 = ε • (T.field W p.2 * T.field V p.1)) :
      ∀ᵐ a ∂D.μ, ∀ p ∈ near, comm (D.F a) V W ε p.1 p.2 0 = 0 :=
    comm_descends hL hT ha hF sp V W ε (fun _ => 0) continuous_const near
      (fun p hp => ⟨hp.1, hp.2.1, HasCompactSupport.zero⟩) fun p hp => by
        have := h p hp
        change T.field V p.1 * T.field W p.2 - ε • (T.field W p.2 * T.field V p.1) - T.field W 0 = 0
        rw [this, map_zero, sub_zero, sub_self]
  have a1 : ∀ᵐ a ∂D.μ, ∀ b c : B, ∀ p ∈ near, comm (D.F a) (ev b) c 1 p.1 p.2 0 = 0 := by
    simp only [ae_all_iff]
    exact fun b c => mk _ _ _ fun p hp => by rw [one_smul]; exact loc.local_even _ _ (hev b) _ _ hp.2.2
  have a2 : ∀ᵐ a ∂D.μ, ∀ b c : B, ∀ p ∈ near, comm (D.F a) (od b) (od c) (-1) p.1 p.2 0 = 0 := by
    simp only [ae_all_iff]
    exact fun b c => mk _ _ _ fun p hp => (minus (F := whole T) _ _).mpr <| loc.local_odd _ _ (hod b) (hod c) _ _ hp.2.2
  filter_upwards [a1, a2, hF] with a h1 h2 fa
  have mem (V : T.L) : V ∈ Submodule.span ℂ B := sB ▸ Submodule.mem_top
  constructor
  · intro V W hV f g s
    have := comm_all fa 1 (B := ev '' B) (C := B) (by rintro _ ⟨b, hb, rfl⟩ c hc; exact h1 ⟨b, hb⟩ ⟨c, hc⟩)
      (even_part V hV B (mem V)) (mem W) s
    rwa [one_smul] at this
  · intro V W hV hW f g s
    have := comm_all fa (-1) (B := od '' B) (C := od '' B)
      (by rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩; exact h2 ⟨b, hb⟩ ⟨c, hc⟩)
      (odd_part V hV B (mem V)) (odd_part W hW B (mem W)) s
    exact (minus _ _).mp this

end

section spectrum

variable {T : Theory} {D : Decomposition T}

/-! ## The spectrum in the sectors -/

/-- The words moved by `x`. -/
def shift (T : Theory) (x : E4) : Combo T →ₗ[ℂ] Combo T :=
  Finsupp.lmapDomain ℂ ℂ (List.map fun p => (p.1, Deriv.tr x p.2))

theorem vec_shift {F : Sector T} (hF : Fields F.theory) (x : E4) (X : Combo T) :
    (vec F (shift T x X) : F.H) = F.U.trans x (vec F X) := by
  have w (l : List (T.L × Test)) : (word F (l.map fun p => (p.1, Deriv.tr x p.2)) : F.H) = F.U.trans x (word F l) := by
    induction l with
    | nil => exact (hF.vacuum_trans x).symm
    | cons p l ih =>
      have e := hF.field_trans p.1 x p.2 (Deriv.tr x p.2) (by intro y; simp) (word F l)
      change ((F.field p.1 (Deriv.tr x p.2) (word F (l.map fun p => (p.1, Deriv.tr x p.2))) : F.U.smooth) : F.H) = _
      rw [show word F (l.map fun p => (p.1, Deriv.tr x p.2)) = ⟨F.U.trans x (word F l), PoincareRep.trans_mem (word F l).2 x⟩ from
        Subtype.ext ih]
      exact e.symm
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y a b => simp only [map_add, Submodule.coe_add, a, b]
  | single l c =>
    rw [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, vec_single, vec_single, Submodule.coe_smul, Submodule.coe_smul, w, map_smul]

theorem shift_mem (x : E4) {X : Combo T} (hX : X ∈ cpt T) : shift T x X ∈ cpt T := by
  have : cpt T ≤ (cpt T).comap (shift T x) := by
    rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _, Submodule.span_le,
      ← Finsupp.supported_eq_span_single]
    rintro _ ⟨l, hl, rfl⟩
    change shift T x (Finsupp.single l 1) ∈ cpt T
    rw [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    refine Finsupp.single_mem_supported ℂ _ ?_
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hl q hq).comp_homeomorph (Homeomorph.subRight x)
  exact this hX

/-- Measurable in `a` for each `x` and continuous in `x` for almost every `a`: jointly measurable. -/
theorem joint_measurable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} [SFinite μ] {u : E4 → Λ → ℂ}
    (m : ∀ x, AEStronglyMeasurable (u x) μ) (c : ∀ᵐ a ∂μ, Continuous fun x => u x a) :
    AEStronglyMeasurable (Function.uncurry u) ((volume : Measure E4).prod μ) := by
  classical
  let d := TopologicalSpace.denseSeq E4
  have all : ∀ᵐ a ∂μ, (Continuous fun x => u x a) ∧ ∀ n, u (d n) a = (m (d n)).mk _ a :=
    c.and (ae_all_iff.mpr fun n => (m (d n)).ae_eq_mk)
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.mp all)
  let w : E4 → Λ → ℂ := fun x => Nᶜ.indicator (u x)
  have good {a} (ha : a ∈ Nᶜ) := not_not.mp fun h => ha (hN h)
  have wc (a) : Continuous fun x => w x a := by
    by_cases ha : a ∈ Nᶜ
    · simpa only [w, Set.indicator_of_mem ha] using (good ha).1
    · simpa only [w, Set.indicator_of_notMem ha] using continuous_const
  have wd (n) : StronglyMeasurable (w (d n)) := by
    have : w (d n) = Nᶜ.indicator ((m (d n)).mk _) := by
      funext a
      by_cases ha : a ∈ Nᶜ
      · simp only [w, Set.indicator_of_mem ha, (good ha).2 n]
      · simp only [w, Set.indicator_of_notMem ha]
    rw [this]; exact (m (d n)).stronglyMeasurable_mk.indicator mN.compl
  have wm (x) : StronglyMeasurable (w x) := by
    obtain ⟨y, hy, ty⟩ := mem_closure_iff_seq_limit.mp ((TopologicalSpace.denseRange_denseSeq E4) x)
    choose n hn using hy
    refine stronglyMeasurable_of_tendsto atTop (f := fun k => w (d (n k))) (fun k => wd _) ?_
    rw [tendsto_pi_nhds]
    intro a
    have := ((wc a).tendsto x).comp ty
    simpa only [Function.comp_def, ← hn] using this
  refine ⟨Function.uncurry w, stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable wc wm, ?_⟩
  have : ∀ᵐ p ∂((volume : Measure E4).prod μ), p.2 ∈ Nᶜ :=
    Measure.quasiMeasurePreserving_snd.ae (compl_mem_ae_iff.mpr zN)
  filter_upwards [this] with p hp
  exact (Set.indicator_of_mem hp (u p.1)).symm

/-- Smears of the translations average. -/
theorem average_smear (hT : Fields T) (ha : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) {X : Combo T} (hX : X ∈ cpt T) (g : Test) :
    Integrable (fun a => ⟪(vec (D.F a) X : (D.F a).H), ∫ x, g x • (D.F a).U.trans x (vec (D.F a) X)⟫_ℂ) D.μ ∧
    ∫ a, ⟪(vec (D.F a) X : (D.F a).H), ∫ x, g x • (D.F a).U.trans x (vec (D.F a) X)⟫_ℂ ∂D.μ =
      ⟪(vec (whole T) X : T.H), ∫ x, g x • T.U.trans x (vec (whole T) X : T.H)⟫_ℂ := by
  let u : E4 → D.Λ → ℂ := fun x a => ⟪(vec (D.F a) X : (D.F a).H), (vec (D.F a) (shift T x X) : (D.F a).H)⟫_ℂ
  have av (x) := average hT ha hF (shift_mem x hX) hX
  have ut {a} (fa : Fields (D.F a).theory) (x) :
      u x a = ⟪(vec (D.F a) X : (D.F a).H), (D.F a).U.trans x (vec (D.F a) X)⟫_ℂ := by
    simp only [u, vec_shift fa]
  have jm : AEStronglyMeasurable (Function.uncurry u) ((volume : Measure E4).prod D.μ) := by
    refine joint_measurable (fun x => (av x).1.aestronglyMeasurable) ?_
    filter_upwards [hF] with a fa
    simp only [ut fa]
    exact continuous_const.inner ((D.F a).U.trans_continuous _)
  have ji : Integrable (Function.uncurry fun x a => g x * u x a) ((volume : Measure E4).prod D.μ) := by
    refine ((g.integrable (μ := volume)).norm.mul_prod (average_sq hT ha hF hX).1).mono'
      ((g.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul jm) ?_
    have : ∀ᵐ p ∂((volume : Measure E4).prod D.μ), Fields (D.F p.2).theory := Measure.quasiMeasurePreserving_snd.ae hF
    filter_upwards [this] with p fp
    change ‖g p.1 * u p.1 p.2‖ ≤ ‖g p.1‖ * _
    rw [norm_mul, ut fp]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (le_of_eq ?_)) (norm_nonneg _)
    rw [LinearIsometryEquiv.norm_map, sq]
  have e {a} (fa : Fields (D.F a).theory) :
      ⟪(vec (D.F a) X : (D.F a).H), ∫ x, g x • (D.F a).U.trans x (vec (D.F a) X)⟫_ℂ = ∫ x, g x * u x a := by
    rw [← integral_inner ((D.F a).U.smear_integrable g _)]
    simp only [inner_smul_right, ut fa]
  have ee : (fun a => ⟪(vec (D.F a) X : (D.F a).H), ∫ x, g x • (D.F a).U.trans x (vec (D.F a) X)⟫_ℂ) =ᵐ[D.μ]
      fun a => ∫ x, g x * u x a := hF.mono fun a fa => e fa
  refine ⟨ji.integral_prod_right.congr ee.symm, ?_⟩
  rw [integral_congr_ae ee, ← integral_integral_swap ji, ← integral_inner (T.U.smear_integrable g _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ∫ a, g x * u x a ∂D.μ = ⟪(vec (whole T) X : T.H), g x • T.U.trans x (vec (whole T) X : T.H)⟫_ℂ
  rw [integral_const_mul, inner_smul_right, (av x).2]
  congr 2
  exact vec_shift (F := whole T) hT x X

/-- The square of a smear is a smear. -/
theorem smear_square (f : Test) : ∃ g : Test, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (v : H), ⟪v, ∫ x, g x • U.trans x v⟫_ℂ = ((‖∫ x, f x • U.trans x v‖ ^ 2 : ℝ) : ℂ) := by
  let r : Test := Deriv.cj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f)
  have hr (x) : r x = conj (f (-x)) := rfl
  refine ⟨Band.conv r f, fun U v => ?_⟩
  change ⟪v, Band.smear U (Band.conv r f) v⟫_ℂ = _
  rw [Band.smear_conv]
  have := Smear.smear_adjoint U f r hr v (Band.smear U f v)
  refine this.symm.trans ?_
  change ⟪Band.smear U f v, Band.smear U f v⟫_ℂ = ((‖Band.smear U f v‖ ^ 2 : ℝ) : ℂ)
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- A smear is continuous in the test function. -/
theorem smear_cont {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (v : H) :
    Continuous fun f : Test => Band.smear U f v := by
  have b (f : Test) : ‖Band.smear U f v‖ ≤ ‖v‖ * ‖f.toLp 1 (volume : Measure E4)‖ := by
    have e : ‖f.toLp 1 (volume : Measure E4)‖ = ∫ x, ‖f x‖ := by
      rw [SchwartzMap.norm_toLp, eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm f.integrable.aestronglyMeasurable]
    rw [e, Band.smear_apply (U := U)]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const]
    exact mul_comm _ _
  rw [continuous_iff_continuousAt]
  intro f
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun g : Test => ‖v‖ * ‖(g - f).toLp 1 (volume : Measure E4)‖)
    (fun _ => norm_nonneg _) (fun g => ?_) ?_)
  · rw [← Band.smear_sub (U := U)]; exact b (g - f)
  · have c : Continuous fun g : Test => ‖v‖ * ‖(g - f).toLp 1 (volume : Measure E4)‖ :=
      continuous_const.mul (((SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure E4)).continuous.comp (continuous_id.sub continuous_const)).norm)
    have := c.tendsto f
    simpa [SchwartzMap.norm_toLp, FunLike.coe_zero] using this

theorem all_separable (S : Set Test) : TopologicalSpace.IsSeparable S := by
  refine (compact_separable.closure).mono fun f _ => ?_
  obtain ⟨u, cu, -, tu⟩ := exists_cut f
  exact mem_closure_of_tendsto tu (Eventually.of_forall cu)

/-- The spectrum of almost every sector lies in the spectrum of the mixture. -/
theorem spectrum_descends (hL : LabelSpaces T) (hT : Fields T) (ha : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory)
    {S : Set E4} (sp : T.U.SpectrumIn S) : ∀ᵐ a ∂D.μ, (D.F a).U.SpectrumIn S := by
  obtain ⟨A, cA, hA, dA⟩ := countableWords T hL
  obtain ⟨B, hB, cB, dB⟩ := dense_part (all_separable {f : Test | Disjoint (tsupport (PoincareRep.symbol f)) S})
  have := cA.to_subtype
  have := cB.to_subtype
  have all : ∀ᵐ a ∂D.μ, ∀ (f : B) (X : A), Band.smear (D.F a).U f.1 (vec (D.F a) X) = 0 := by
    simp only [ae_all_iff]
    intro f X
    obtain ⟨g, hg⟩ := smear_square f.1
    obtain ⟨i, e⟩ := average_smear hT ha hF (hA X.2) g
    simp only [hg] at i e
    rw [sp f.1 (hB f.2), norm_zero, zero_pow two_ne_zero, integral_complex_ofReal] at e
    have i' : Integrable (fun a => ‖∫ x, f.1 x • (D.F a).U.trans x (vec (D.F a) X)‖ ^ 2) D.μ := by
      simpa only [RCLike.re_to_complex, ofReal_re] using i.re
    have := (integral_eq_zero_iff_of_nonneg (fun a => by positivity) i').mp (by exact_mod_cast e)
    filter_upwards [this] with a h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  filter_upwards [all, hF] with a z fa f hf v
  have low (f : B) (w : (D.F a).U.smooth) : Band.smear (D.F a).U f.1 w = 0 := by
    have cl : IsClosed {v | Band.smear (D.F a).U f.1 v = 0} := isClosed_eq (Band.smear (D.F a).U f.1).continuous continuous_const
    have s : (w : (D.F a).H) ∈ closure {v | Band.smear (D.F a).U f.1 v = 0} := by
      refine Metric.mem_closure_iff.mpr fun ε ε0 => ?_
      obtain ⟨X, hX, e⟩ := dA (D.F a) fa w 0 ε ε0
      rw [Point.energy_zero, Submodule.coe_sub, ← dist_eq_norm] at e
      exact ⟨_, z f ⟨X, hX⟩, e⟩
    rwa [cl.closure_eq] at s
  have one (f : B) (v : (D.F a).H) : Band.smear (D.F a).U f.1 v = 0 := by
    refine Band.eq_zero_of_smear (D.F a).U fun g => ?_
    rw [Band.smear_comm]
    exact low f ⟨_, Band.smear_mem_smooth _ g v⟩
  have cl : IsClosed {f : Test | Band.smear (D.F a).U f v = 0} := isClosed_eq (smear_cont _ v) continuous_const
  exact closure_minimal (fun g hg => one ⟨g, hg⟩ v) cl (dB hf)

end spectrum

/-! ## Disintegration -/

/-- The central projections of a mixture, as a measure on a standard space: `R E` is the projection on the vacua
in `E`. -/
structure Central (T : Theory) where
  Λ : Type
  [meas : MeasurableSpace Λ]
  [borel : StandardBorelSpace Λ]
  μ : Measure Λ
  prob : IsProbabilityMeasure μ
  R : Set Λ → T.H →L[ℂ] T.H
  symm : ∀ E, MeasurableSet E → ∀ v w, ⟪w, R E v⟫_ℂ = ⟪R E w, v⟫_ℂ
  mul : ∀ E E', MeasurableSet E → MeasurableSet E' → ∀ v, R E (R E' v) = R (E ∩ E') v
  univ : ∀ v, R Set.univ v = v
  union : ∀ E : ℕ → Set Λ, (∀ n, MeasurableSet (E n)) → Pairwise (Function.onFun Disjoint E) → ∀ v,
    HasSum (fun n => R (E n) v) (R (⋃ n, E n) v)
  vacuum : ∀ E, MeasurableSet E → ⟪(T.Ω : T.H), R E T.Ω⟫_ℂ = ((μ E).toReal : ℂ)
  trans : ∀ E, MeasurableSet E → ∀ x v, R E (T.U.trans x v) = T.U.trans x (R E v)
  field : ∀ E, MeasurableSet E → ∀ V h (v w : T.U.smooth), (w : T.H) = R E v → (T.field V h w : T.H) = R E (T.field V h v)
  total : ∀ v, (∀ x, T.U.trans x v = v) →
    v ∈ closure (Submodule.span ℂ {w | ∃ E, MeasurableSet E ∧ w = R E T.Ω} : Set T.H)

attribute [instance] Central.meas Central.borel

/-- What `SectorFibres` has to give. The other clauses of `Fibres` follow: the spectrum from the mixture (`spectrum_descends`), density for all
powers of the energy from density in the norm (`LocalCore.cyclic`), and the invariance of the vacuum under the Lorentz group from the
uniqueness of the vacuum (`VacuumBalance.vacuum_lor`). -/
structure FibreLaws {T : Theory} (C : Central T) (F : C.Λ → Sector T) : Prop where
  value : ∀ l : List (T.L × Test), (∀ q ∈ l, HasCompactSupport q.2) →
    Integrable (fun a => vev (F a).theory l) C.μ ∧ ∀ E, MeasurableSet E →
      ∫ a in E, vev (F a).theory l ∂C.μ = ⟪(T.Ω : T.H), C.R E (word (whole T) l : T.H)⟫_ℂ
  fields : ∀ᵐ a ∂C.μ, NormFields (F a).theory
  field_lor : ∀ᵐ a ∂C.μ, ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj → (∀ x, h' (lorentz A x) = h x) →
    ∀ v : (F a).U.smooth, (F a).U.lor A ((F a).field V h v) =
      ((F a).field (T.rot (A, A') V) h' ⟨(F a).U.lor A v, PoincareRep.lor_mem v.2 A⟩ : (F a).H)
  bounded : ∀ V, ∃ N : ℕ, ∀ k, ∃ (c : ℝ) (s : Finset (ℕ × ℕ)), ∀ᵐ a ∂C.μ, ∀ (h : Test) w,
    ‖((F a).U.energy k ((F a).field V h w) : (F a).H)‖ ≤
      c * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖((F a).U.energy (k + N) w : (F a).H)‖

/-- **Leaf.** Every vector that is invariant under translations is invariant under the Lorentz group.
Paper: OA Schedule sectors, Theorem 1, proof §2. That proof starts from Euclidean words. Here the theory is given at real time, so the
Euclidean continuation of its words (Bargmann, Hall and Wightman, with locality) comes first; this step is argued only in
Review 3, step 2, in one paragraph.
Owner: U10. Closest: `actualCommonLorentz_extension`, which assumes the statement (`hFix`). -/
def LorentzFixed : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → Fields T → Locality T → Relativity T →
    ∀ v : T.H, (∀ x, T.U.trans x v = v) → ∀ A, T.U.lor A v = v

/-- **Leaf.** The projections of the commutant of the fields, as a measure on a standard space, and `Ω` is cyclic for them on the invariant
vectors. Paper: OA Schedule sectors, Theorem 2 (a), (b) and §4, (12); Review 3, steps 1, 3, 4. Owner: U10.
Closest: `XuGap.actualCommonGraph_exactAbelian` and `actualCommonCenterPVM_exists`; both are about upstream's selected graph and not
about an arbitrary `Theory`. -/
def CentralMeasure : Prop :=
  ∀ T : Theory, LabelSpaces T → Fields T → Locality T → Relativity T → Nonempty (Central T)

/-- **Leaf.** The direct integral: a sector for each point, with the fields, the energy bounds with common constants and the Poincaré group.
The clauses hold outside one null set; the constants of the bounds are chosen before the null set.
Paper: OA Schedule sectors, Theorem 3 (4) and (a); Review 3, steps 4 to 6. Owner: U10 (RN packets). Closest: `mass_gap_u10_actual_RN_selected_typed_sector_dec29`,
a receiver whose inputs are the relations of the sector. -/
def SectorFibres : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → Fields T → Relativity T → ∀ C : Central T,
    (∀ E, MeasurableSet E → ∀ A (v : T.U.smooth), C.R E (T.U.lor A v) = T.U.lor A (C.R E v)) →
    ∃ F : C.Λ → Sector T, FibreLaws C F

/-- **Leaf.** Almost every sector has one vacuum. Paper: OA Schedule sectors, Theorem 3 (c), from (12); Review 3, steps 4 and 6. Owner: U10, U18.
Closest: the ground cut packets, where the projection on the vacuum of a fibre is an input. -/
def SectorVacuum : Prop :=
  ∀ T : Theory, LabelSpaces T → Fields T → Relativity T → ∀ (C : Central T) (F : C.Λ → Sector T), FibreLaws C F →
    (∀ᵐ a ∂C.μ, Fields (F a).theory ∧ (F a).U.SpectrumIn forwardCone) → ∀ᵐ a ∂C.μ, VacuumUnique (F a).theory

section glue

variable {T : Theory}

theorem fixed_smooth {v : T.H} (h : ∀ x, T.U.trans x v = v) : v ∈ T.U.smooth := by
  change ContDiff ℝ ∞ fun x => T.U.trans x v
  simp only [h]; exact contDiff_const

/-- `R E` on smooth vectors. -/
def Central.res (C : Central T) {E : Set C.Λ} (hE : MeasurableSet E) (v : T.U.smooth) : T.U.smooth :=
  ⟨C.R E v, by
    change ContDiff ℝ ∞ fun x => T.U.trans x (C.R E v)
    simp only [← C.trans E hE]
    exact ((C.R E).restrictScalars ℝ).contDiff.comp v.2⟩

theorem res_prod (C : Central T) {E : Set C.Λ} (hE : MeasurableSet E) (l : List (T.L × Test)) (v : T.U.smooth) :
    C.R E ((l.map fun p => T.field p.1 p.2).prod v : T.U.smooth) = ((l.map fun p => T.field p.1 p.2).prod (C.res hE v) : T.U.smooth) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    exact (C.field E hE p.1 p.2 _ _ ih.symm).symm

/-- The word moved by a Lorentz map. -/
def turn (T : Theory) (A : SL2) (l : List (T.L × Test)) : List (T.L × Test) :=
  l.map fun p => (T.rot (A, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) p.1, GoT.pb A p.2)

theorem lor_prod (hr : Relativity T) (A : SL2) (l : List (T.L × Test)) (v : T.U.smooth) :
    GoT.lo T A ((l.map fun p => T.field p.1 p.2).prod v) =
      ((turn T A l).map fun p => T.field p.1 p.2).prod (GoT.lo T A v) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [turn, List.map_cons, List.prod_cons, Module.End.mul_apply] at ih ⊢
    rw [← ih]
    refine Subtype.ext (hr.field_lor p.1 A _ p.2 (GoT.pb A p.2) rfl (fun x => ?_) _)
    change p.2 (lorentz A⁻¹ (lorentz A x)) = p.2 x
    rw [GoT.lorentz_inv]

/-- The central projections commute with the Lorentz group. -/
theorem res_lor (hF : Fields T) (hr : Relativity T) (C : Central T)
    (fx : ∀ v : T.H, (∀ x, T.U.trans x v = v) → ∀ A, T.U.lor A v = v) {E : Set C.Λ} (hE : MeasurableSet E) (A : SL2)
    (v : T.U.smooth) : C.R E (T.U.lor A v) = T.U.lor A (C.R E v) := by
  have loc : ∀ w ∈ T.localVectors, C.R E (T.U.lor A w) = T.U.lor A (C.R E w) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | zero => simp
    | add a b _ _ x y => simp only [Submodule.coe_add, map_add, x, y]
    | smul c a _ x => simp only [Submodule.coe_smul, map_smul, x]
    | mem w hw =>
      obtain ⟨l, -, rfl⟩ := hw
      have o : GoT.lo T A T.Ω = T.Ω := Subtype.ext (hr.vacuum_lor A)
      have o' : GoT.lo T A (C.res hE T.Ω) = C.res hE T.Ω := Subtype.ext (fx _ (fun x => by
        change T.U.trans x (C.R E T.Ω) = C.R E T.Ω
        rw [← C.trans E hE, hF.vacuum_trans]) A)
      have e1 := congrArg Subtype.val (lor_prod hr A l T.Ω)
      have e2 := congrArg Subtype.val (lor_prod hr A l (C.res hE T.Ω))
      rw [o] at e1
      rw [o'] at e2
      change T.U.lor A _ = _ at e1
      change T.U.lor A _ = _ at e2
      rw [e1, res_prod C hE, res_prod C hE, e2]
  have cl : IsClosed {w : T.H | C.R E (T.U.lor A w) = T.U.lor A (C.R E w)} :=
    isClosed_eq ((C.R E).continuous.comp (T.U.lor A).continuous) ((T.U.lor A).continuous.comp (C.R E).continuous)
  have : (v : T.H) ∈ closure {w : T.H | C.R E (T.U.lor A w) = T.U.lor A (C.R E w)} := by
    refine Metric.mem_closure_iff.mpr fun s s0 => ?_
    obtain ⟨w, hw, h⟩ := hF.cyclic v 0 s s0
    rw [Point.energy_zero, Submodule.coe_sub] at h
    exact ⟨w, loc w hw, by rwa [dist_eq_norm]⟩
  rwa [cl.closure_eq] at this

end glue

end LatticeDag.Sectors
