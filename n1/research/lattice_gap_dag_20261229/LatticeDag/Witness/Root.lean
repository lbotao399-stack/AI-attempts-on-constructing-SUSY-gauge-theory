import LatticeDag.Witness.Limit
import LatticeDag.Charges
import LatticeDag.Energy
import GoT.Sanity

/-!
# `ChargeWitness` from `EuclideanWard`

`Charges.ChargeWitness` is no longer a leaf about the lattice. `EuclideanWard` gives the flux of the supercurrents in the Euclidean
functional; the functional exists by `exists_limitA`. What remains is one statement without lattice, `WardAtRealTime`: the same identity
for the charge at real time.
-/

noncomputable section
open scoped SchwartzMap InnerProductSpace ComplexConjugate
open Filter Topology Function Set GoT GoT.Theory LatticeGap LatticeGap.Xi MeasureTheory
open LatticeDag LatticeDag.Xi LatticeDag.FieldNodes
namespace LatticeDag.ChargeWitness

/-- **Leaf. Closed: no lattice.** In a reconstructed theory let `J` be an odd conserved current. If in the Euclidean functional the flux of `J` around
a field is the field with the label `δ V`, for every separated word, then at real time the graded commutator of the localized charge of `J`
with `V` is the field `δ V`, between any other fields. It is `Energy.FluxAtRealTime` for words of any length, with the flux given by `Ward`.
Source: OA `overlap_locality_dec26.md` Theorem 2 (5), with (6) of its proof; in this geometry OA `overlap_schedule_operators_dec26.md` Theorem 4 (b) (9).
Owner: nobody; `FluxAtRealTime`, which upstream claimed on 2026-12-30, has the same proof. Write a line on #1686 before starting. Closest merged: `actualRNGraphLaw_local`. -/
def WardAtRealTime : Prop :=
  ∀ S G o M, Axioms S G o → ∀ B : Built S G o M, ∀ (J : Fin 4 → M.T.L) (δ : Module.End ℂ M.T.L),
    (∀ μ, M.T.par (J μ) = -J μ) → ∑ μ, M.T.der μ (J μ) = 0 →
    ∀ ω : Word M.T.L → ℂ, Rep (kernelOf G M B.onto) ω → Ward M.T ω J δ →
    ∀ (a b : Word M.T.L), (∀ p ∈ a, HasCompactSupport p.2) → (∀ p ∈ b, HasCompactSupport p.2) →
    ∀ (V : M.T.L) (f h : Test) (ρ τ r : ℝ), InDiamond ρ h → 2 * ρ + τ < r → ChargeProfile τ r f →
      vev M.T (a ++ (J 0, f) :: (V, h) :: b) - vev M.T (a ++ (M.T.par V, h) :: (J 0, f) :: b) = vev M.T (a ++ (δ V, h) :: b)

/-! ## A profile with a given time dependence -/

theorem exists_profile_with {τ : ℝ} (r : ℝ) (η : ℝ → ℝ) (ηs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (ηt : tsupport η ⊆ Icc (-τ) τ)
    (η1 : ∫ t, η t = 1) : ∃ g : Test, ChargeProfile τ r g ∧ (∀ x, τ < |x 0| → g x = 0) ∧ ∀ x, spaceSq x ≤ r ^ 2 → g x = (η (x 0) : ℂ) := by
  let c : ContDiffBump (0 : ℝ) := ⟨r ^ 2 + 1, r ^ 2 + 2, by positivity, by linarith⟩
  let q : (Fin 3 → ℝ) → ℝ := fun y => ∑ k, y k ^ 2
  let g : E4 → ℂ := fun x => ((η (x 0) * c (q fun k => x k.succ) : ℝ) : ℂ)
  have co (i : Fin 4) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : E4 => x i := (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff
  have gs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    refine Complex.ofRealCLM.contDiff.comp ((ηs.comp (co 0)).mul (c.contDiff.comp ?_))
    exact ContDiff.sum fun k _ => (co k.succ).pow 2
  have out (x : E4) (hx : τ < |x 0|) : η (x 0) = 0 := image_eq_zero_of_nmem_tsupport fun m => hx.not_le (abs_le.2 (ηt m))
  have one (y : Fin 3 → ℝ) (hy : ∑ k, y k ^ 2 ≤ r ^ 2) : c (q y) = 1 := by
    refine c.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    exact hy.trans (by simp [c])
  have gc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (√(τ ^ 2 + (r ^ 2 + 2)))) fun x hx => ?_
    have h1 : |x 0| ≤ τ := not_lt.1 fun h => hx (by simp [g, out x h])
    have h2 : c (q fun k => x k.succ) ≠ 0 := fun h => hx (by simp [g, h])
    have k2 : (q fun k => x k.succ) ∈ Metric.ball (0 : ℝ) (r ^ 2 + 2) := by
      have : (q fun k => x k.succ) ∈ Function.support c := h2
      rwa [c.support_eq] at this
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at k2
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_succ]
    have s1 : ‖x 0‖ ^ 2 ≤ τ ^ 2 := by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 : ∑ k : Fin 3, ‖x k.succ‖ ^ 2 ≤ r ^ 2 + 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
      exact (le_abs_self _).trans k2.le
    linarith
  refine ⟨gc.toSchwartzMap gs, ⟨gc, η, fun y => c (q y), fun x => rfl, ηt, η1, one⟩, fun x hx => ?_, fun x hx => ?_⟩
  · change g x = 0; simp [g, out x hx]
  · change g x = _
    simp only [g]
    rw [one _ hx, mul_one]

/-! ## From expectation values to operators -/

section
variable {T : Theory} (hf : Fields T)
include hf

theorem adj_field (V) (h : Test) : Charges.HasAdj (T.field V h) :=
  ⟨T.field (T.star V) (Deriv.cj h), hf.field_star V h (Deriv.cj h) (Deriv.cj_apply h)⟩

/-- A vector is zero if `⟨Ω, φ ⋯ φ u⟩` is zero for all words. -/
theorem zero_of_words (u : T.U.smooth)
    (h : ∀ a : Word T.L, (∀ p ∈ a, HasCompactSupport p.2) → ⟪(T.Ω : T.H), (wop T a u : T.H)⟫_ℂ = 0) : u = 0 := by
  refine Charges.ortho hf u fun w hw => ?_
  refine Submodule.span_induction (p := fun (w : T.U.smooth) _ => ⟪(w : T.H), (u : T.H)⟫_ℂ = 0) ?_ (by simp)
    (fun a b _ _ ha hb => by beta_reduce at ha hb ⊢; rw [Submodule.coe_add, inner_add_left, ha, hb, add_zero])
    (fun c a _ ha => by beta_reduce at ha ⊢; rw [Submodule.coe_smul, inner_smul_left, ha, mul_zero]) hw
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l', hl', e⟩ := word_left hf l hl
  exact (e _ _).trans (h l' hl')

/-- An operator with an adjoint is zero if its expectation values between fields are zero. -/
theorem op_zero {Z : Module.End ℂ T.U.smooth} (ha : Charges.HasAdj Z)
    (h : ∀ a b : Word T.L, (∀ p ∈ a, HasCompactSupport p.2) → (∀ p ∈ b, HasCompactSupport p.2) →
      ⟪(T.Ω : T.H), ((a.map fun p => T.field p.1 p.2).prod (Z ((b.map fun p => T.field p.1 p.2).prod T.Ω)) : T.H)⟫_ℂ = 0) : Z = 0 := by
  have loc : ∀ v ∈ T.localVectors, Z v = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => Z v = 0) ?_ (map_zero _)
      (fun a b _ _ ha hb => by show Z (a + b) = 0; rw [map_add, ha, hb, add_zero])
      (fun c a _ ha => by show Z (c • a) = 0; rw [map_smul, ha, smul_zero]) hv
    rintro _ ⟨b, hb, rfl⟩
    exact zero_of_words hf _ fun a ha => h a b ha hb
  obtain ⟨A, hA⟩ := ha
  refine LinearMap.ext fun v => Charges.ortho hf _ fun w _ => ?_
  have : A w = 0 := Charges.ortho hf _ fun z hz => by rw [← inner_conj_symm, ← hA, loc z hz]; simp
  rw [hA, this]; simp

theorem commutator_of_vev (J V V' W : T.L) (f h : Test)
    (e : ∀ a b : Word T.L, (∀ p ∈ a, HasCompactSupport p.2) → (∀ p ∈ b, HasCompactSupport p.2) →
      vev T (a ++ (J, f) :: (V, h) :: b) - vev T (a ++ (V', h) :: (J, f) :: b) = vev T (a ++ (W, h) :: b)) :
    T.field J f * T.field V h - T.field V' h * T.field J f = T.field W h := by
  have aj (V) (h : Test) := adj_field hf V h
  refine sub_eq_zero.1 (op_zero hf ((((aj J f).mul (aj V h)).sub ((aj V' h).mul (aj J f))).sub (aj W h)) fun a b ha hb => ?_)
  have := sub_eq_zero.2 (e a b ha hb)
  simp only [vev, List.map_append, List.map_cons, List.prod_append, List.prod_cons, Module.End.mul_apply] at this
  simpa only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, Submodule.coe_sub, inner_sub_right] using this

end

/-! ## The theorem -/

/-- **`ChargeWitness` is a theorem.** The premises are facts that `final_of_leaves` has before `ChargeWitness` is used, the leaf `EuclideanWard`, and the
closed statement `WardAtRealTime`. -/
theorem chargeWitness_of_ward {P : Programme} {E : Euclid P} (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (cons : Charges.CurrentConserved P) (real : WardAtRealTime)
    (ward : EuclideanWard P) : Charges.ChargeWitness P := by
  intro s e0
  have B := built l c chosen s
  have ax : Axioms s.S (E.G s) (E.o s) := ⟨l.points s, l.trans s, l.rot s, l.der s, l.refl s, l.bound s⟩
  obtain ⟨e, he, hω⟩ := exists_limitA words s B
  have r := rep_of_limit words s B strictMono_id he hω
  have w := ward s B.onto e0 id e _ strictMono_id he hω
  intro ρ τ R _ _ m η ηs _ ηt η1
  obtain ⟨g, hg, g0, g1⟩ := exists_profile_with R η ηs ηt η1
  refine ⟨g, hg.1, g0, g1, fun V h _ hd α => ⟨?_, ?_⟩⟩
  · exact commutator_of_vev B.fields _ _ _ _ _ _ fun a b ha hb =>
      real _ _ _ _ ax B _ _ (fun μ => ((odd s).1 μ α).1) ((cons s e0).1 α) _ r (w α).1 a b ha hb V g h ρ τ R hd m hg
  · exact commutator_of_vev B.fields _ _ _ _ _ _ fun a b ha hb =>
      real _ _ _ _ ax B _ _ (fun μ => ((odd s).1 μ α).2) ((cons s e0).2.1 α) _ r (w α).2 a b ha hb V g h ρ τ R hd m hg

end LatticeDag.ChargeWitness
