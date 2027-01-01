import GoT.Defs
import GoT.Lib.Band
import GoT.Lib.Deriv
import GoT.Lib.Energy
import GoT.Lib.Move
import GoT.Lib.Point
import GoT.Lib.Shrink
import GoT.Lib.Smear
import GoT.Lib.Terms
import GoT.Proof.EnergyDense
import GoT.Proof.SymbolBound
import GoT.Stmt.EnergyDense
import GoT.Stmt.LowEnergy
import GoT.Stmt.SymbolBound
import LatticeDag.SectorNodes
import LatticeGap.Checks.Sector
import GapAverage.Port.SectorValues
import LatticeGap.Nodes
import GapAverage.Port.SectorStatements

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

open GapAverage.Port

namespace LatticeDag.Sectors

/-! ## Words of fields in the mixture and in a sector -/

variable {T : Theory} {D : Decomposition T}

instance : IsProbabilityMeasure D.μ := D.prob

theorem good_fields (hD : MixtureLaws D) : ∀ᵐ a ∂D.μ, Fields (D.F a).theory := hD.operators.mono fun _ h => h.fields

theorem norm_le_of_re {z : ℂ} {h : ℝ} {u : ℕ → ℂ} (hu : DenseRange u)
    (b : ∀ n, (conj (u n) * z).re ≤ ‖u n‖ * h) : ‖z‖ ≤ h := by
  have all (c : ℂ) : (conj c * z).re ≤ ‖c‖ * h := by
    refine hu.induction_on (p := fun c => (conj c * z).re ≤ ‖c‖ * h) c ?_ b
    exact isClosed_le (Complex.continuous_re.comp ((Complex.continuous_conj).mul continuous_const))
      (continuous_norm.mul continuous_const)
  have := all z
  rw [mul_comm, Complex.mul_conj, ofReal_re, normSq_eq_norm_sq, sq] at this
  by_cases h0 : ‖z‖ = 0
  · have : ∀ c : ℂ, c ≠ 0 → 0 ≤ h := fun c hc => by
      have := all c
      rw [norm_eq_zero.mp h0, mul_zero, zero_re] at this
      exact nonneg_of_mul_nonneg_right this (norm_pos_iff.mpr hc)
    rw [h0]; exact this 1 one_ne_zero
  · exact le_of_mul_le_mul_left this (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

theorem sqrt_opt {p q x B : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (h : ∀ t : ℚ, 0 < t → x ≤ B * (((t : ℝ) * p + (t : ℝ)⁻¹ * q) / 2)) : x ≤ B * (√p * √q) := by
  have real (t : ℝ) (t0 : 0 < t) : x ≤ B * ((t * p + t⁻¹ * q) / 2) := by
    have c : ContinuousAt (fun t : ℝ => B * ((t * p + t⁻¹ * q) / 2)) t := by
      have : ContinuousAt (fun t : ℝ => t⁻¹) t := continuousAt_inv₀ t0.ne'
      fun_prop
    by_contra lt
    push_neg at lt
    have ev := (c.eventually_lt continuousAt_const lt).and (lt_mem_nhds t0)
    obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp ev
    obtain ⟨y, y1, y2⟩ := exists_rat_btwn (show t < t + r by linarith)
    have := @hs (y : ℝ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [h y (by exact_mod_cast this.2), this.1]
  have step (e : ℝ) (e0 : 0 < e) : x ≤ B * (√(p + e) * √(q + e)) := by
    have a : 0 < √(p + e) := Real.sqrt_pos.mpr (by linarith)
    have b : 0 < √(q + e) := Real.sqrt_pos.mpr (by linarith)
    refine (real (√(q + e) / √(p + e)) (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hB
    have a2 := Real.sq_sqrt (show 0 ≤ p + e by linarith)
    have b2 := Real.sq_sqrt (show 0 ≤ q + e by linarith)
    generalize √(p + e) = A at *
    generalize √(q + e) = C at *
    have : (C / A * p + (C / A)⁻¹ * q) / 2 ≤ (C / A * A ^ 2 + (C / A)⁻¹ * C ^ 2) / 2 := by
      gcongr <;> linarith
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have c : Tendsto (fun e : ℝ => B * (√(p + e) * √(q + e))) (𝓝[>] 0) (𝓝 (B * (√(p + 0) * √(q + 0)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  simp only [add_zero] at c
  exact ge_of_tendsto c (eventually_mem_nhdsWithin.mono fun e he => step e he)

/-- SECTORS.md §3.2 steps 3, 4. A bound of the limits of all set integrals of a sequence that converges
almost everywhere gives the pointwise bound of the limit. -/
theorem pointwise_limit {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} [IsFiniteMeasure μ]
    {u : ℕ → Λ → ℂ} {r : Λ → ℂ} {p q : Λ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hi : ∀ j, Integrable (u j) μ) (hp : Integrable p μ) (hq : Integrable q μ)
    (p0 : ∀ a, 0 ≤ p a) (q0 : ∀ a, 0 ≤ q a)
    (hl : ∀ᵐ a ∂μ, Tendsto (fun j => u j a) atTop (𝓝 (r a)))
    (hE : ∀ E, MeasurableSet E → ∀ s > 0, ∀ᶠ j in atTop,
      ‖∫ a in E, u j a ∂μ‖ ≤ B * (√(∫ a in E, p a ∂μ) * √(∫ a in E, q a ∂μ)) + s) :
    ∀ᵐ a ∂μ, ‖r a‖ ≤ B * (√(p a) * √(q a)) := by
  let w (j : ℕ) : Λ → ℂ := (hi j).1.mk
  have hw (j) : u j =ᵐ[μ] w j := (hi j).1.ae_eq_mk
  have mw (j) : StronglyMeasurable (w j) := (hi j).1.stronglyMeasurable_mk
  have mr : AEStronglyMeasurable r μ := aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hi j).1) hl
  let S (n : ℕ) : Set Λ := {a | ∀ j, ‖w j a‖ ≤ n}
  have mS (n : ℕ) : MeasurableSet (S n) := by
    have : S n = ⋂ j, {a | ‖w j a‖ ≤ n} := by ext; simp [S]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le (mw j).measurable.norm measurable_const
  have hwl : ∀ᵐ a ∂μ, Tendsto (fun j => w j a) atTop (𝓝 (r a)) := by
    filter_upwards [hl, ae_all_iff.mpr hw] with a h1 h2
    exact h1.congr h2
  have cover : ∀ᵐ a ∂μ, ∃ n, a ∈ S n := by
    filter_upwards [hwl] with a ha
    obtain ⟨C, hC⟩ := (ha.norm.bddAbove_range)
    obtain ⟨n, hn⟩ := exists_nat_ge C
    exact ⟨n, fun j => (hC ⟨j, rfl⟩).trans hn⟩
  have bound (n : ℕ) : ∀ᵐ a ∂μ.restrict (S n), ‖r a‖ ≤ n := by
    rw [ae_restrict_iff' (mS n)]
    filter_upwards [hwl] with a ha hS
    exact le_of_tendsto ha.norm (Eventually.of_forall hS)
  have ir (n : ℕ) : Integrable r (μ.restrict (S n)) :=
    (integrable_const (n : ℝ)).mono' mr.restrict (bound n)
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq ℂ
  have main (n k : ℕ) (t : ℚ) (t0 : 0 < t) : ∀ᵐ a ∂μ.restrict (S n),
      (conj (c k) * r a).re ≤ ‖c k‖ * (B * (((t : ℝ) * p a + (t : ℝ)⁻¹ * q a) / 2)) := by
    have t0' : (0 : ℝ) < t := by exact_mod_cast t0
    have ih : Integrable (fun a => ((t : ℝ) * p a + (t : ℝ)⁻¹ * q a) / 2) μ :=
      ((hp.const_mul _).add (hq.const_mul _)).div_const 2
    refine ae_le_of_forall_setIntegral_le ((ir n).const_mul _).re ((ih.const_mul B).const_mul _).restrict
      fun E mE _ => ?_
    rw [Measure.restrict_restrict mE]
    set G := E ∩ S n
    have mG : MeasurableSet G := mE.inter (mS n)
    have irG : IntegrableOn r G μ := by
      have := (ir n).integrableOn (s := E)
      rwa [IntegrableOn, Measure.restrict_restrict mE] at this
    have dom : Tendsto (fun j => ∫ a in G, u j a ∂μ) atTop (𝓝 (∫ a in G, r a ∂μ)) := by
      have : Tendsto (fun j => ∫ a in G, w j a ∂μ) atTop (𝓝 (∫ a in G, r a ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (n : ℝ)) (fun j => (mw j).aestronglyMeasurable)
          (integrable_const _) (fun j => ?_) (ae_restrict_of_ae hwl)
        rw [ae_restrict_iff' mG]
        exact Eventually.of_forall fun a ha => ha.2 j
      exact this.congr fun j => integral_congr_ae (ae_restrict_of_ae ((hw j).mono fun a ha => ha.symm))
    have b1 : ‖∫ a in G, r a ∂μ‖ ≤ B * (√(∫ a in G, p a ∂μ) * √(∫ a in G, q a ∂μ)) :=
      le_of_forall_pos_le_add fun s s0 => le_of_tendsto dom.norm (hE G mG s s0)
    have P0 : 0 ≤ ∫ a in G, p a ∂μ := integral_nonneg p0
    have Q0 : 0 ≤ ∫ a in G, q a ∂μ := integral_nonneg q0
    have b2 : √(∫ a in G, p a ∂μ) * √(∫ a in G, q a ∂μ) ≤
        ((t : ℝ) * ∫ a in G, p a ∂μ) / 2 + ((t : ℝ)⁻¹ * ∫ a in G, q a ∂μ) / 2 := by
      have x2 := Real.sq_sqrt P0
      have y2 := Real.sq_sqrt Q0
      generalize √(∫ a in G, p a ∂μ) = x at *
      generalize √(∫ a in G, q a ∂μ) = y at *
      rw [← x2, ← y2]
      have : 0 ≤ (t : ℝ)⁻¹ * ((t : ℝ) * x - y) ^ 2 := by positivity
      have e : (t : ℝ)⁻¹ * ((t : ℝ) * x - y) ^ 2 = t * x ^ 2 + (t : ℝ)⁻¹ * y ^ 2 - 2 * (x * y) := by
        field_simp; ring
      linarith
    have e1 : ∫ a in G, RCLike.re (conj (c k) * r a) ∂μ = (conj (c k) * ∫ a in G, r a ∂μ).re := by
      rw [integral_re (irG.const_mul _), integral_const_mul]; rfl
    have e2 : ∫ a in G, ‖c k‖ * (B * (((t : ℝ) * p a + (t : ℝ)⁻¹ * q a) / 2)) ∂μ =
        ‖c k‖ * (B * (((t : ℝ) * ∫ a in G, p a ∂μ) / 2 + ((t : ℝ)⁻¹ * ∫ a in G, q a ∂μ) / 2)) := by
      rw [integral_const_mul, integral_const_mul, integral_div,
        integral_add (hp.const_mul _).restrict (hq.const_mul _).restrict, integral_const_mul, integral_const_mul]
      ring
    refine (le_of_eq e1).trans (le_trans ?_ (le_of_eq e2.symm))
    refine (re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    gcongr
    exact b1.trans (by gcongr)
  have fin (n : ℕ) : ∀ᵐ a ∂μ, a ∈ S n → ‖r a‖ ≤ B * (√(p a) * √(q a)) := by
    rw [← ae_restrict_iff' (mS n)]
    have : ∀ᵐ a ∂μ.restrict (S n), ∀ k, ∀ t : ℚ, 0 < t →
        (conj (c k) * r a).re ≤ ‖c k‖ * (B * (((t : ℝ) * p a + (t : ℝ)⁻¹ * q a) / 2)) := by
      rw [ae_all_iff]; intro k
      rw [ae_all_iff]; intro t
      by_cases t0 : 0 < t
      · exact (main n k t t0).mono fun a ha _ => ha
      · exact Eventually.of_forall fun a h => absurd h t0
    filter_upwards [this] with a ha
    exact sqrt_opt (p0 a) (q0 a) hB fun t t0 => norm_le_of_re hc fun k => ha k t t0
  filter_upwards [cover, ae_all_iff.mpr fin] with a ⟨n, hn⟩ h
  exact h n hn

/-- An energy power of a word is a combination of words, the same one in all sectors. [SECTORS.md, Lemma 1]
Proved below: `energyWords`. -/
def EnergyWords : Prop :=
  ∀ (T : Theory) (k : ℕ), ∀ X ∈ cpt T, ∃ X' ∈ cpt T, ∀ F : Sector T, Fields F.theory →
    F.U.energy k (vec F X) = vec F X'

/-- **Leaf.** The part of the scalar product over a set `E` of sectors is given by an operator that commutes with the energy and with the
fields. Paper: SECTORS.md, Lemma 2. Owner: nobody. Closest: `XuGap.actualCommonGraph_exactAbelian` (the commutant is abelian), which does not
start from a decomposition; `D` need not be the central one. -/
def Localization : Prop :=
  ∀ T : Theory, Fields T → ∀ D : Decomposition T, MixtureLaws D → ∀ E, MeasurableSet E →
    ∃ R : Module.End ℂ T.U.smooth, (∀ k v, R (T.U.energy k v) = T.U.energy k (R v)) ∧
      (∀ V (h : Test), HasCompactSupport h → ∀ v, R (T.field V h v) = T.field V h (R v)) ∧
      ∀ X ∈ cpt T, ∀ Y ∈ cpt T, ⟪(R (vec (whole T) Y) : T.H), (R (vec (whole T) X) : T.H)⟫_ℂ =
        ∫ a in E, ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ ∂D.μ

/-- **Leaf.** The product of two fields has a limit at two different points of one time, as a form on smooth vectors, along all shrinking
sequences, and the limit is continuous in the points. The limit is stated for the form and not for vectors. Paper: SECTORS.md, Lemma 4 (a).
Owner: nobody. Closest: `GoT.Proof.PointField` (one field, one vacuum); it has no product and does not use locality. -/
def ProductsConverge : Prop :=
  ∀ T : Theory, Fields T → Locality T → T.U.SpectrumIn forwardCone → ∀ V W (v w : T.U.smooth),
    ∃ K : E4 × E4 → ℂ, ContinuousOn K {p | p.1 0 = p.2 0 ∧ p.1 ≠ p.2} ∧
      ∀ x y : E4, x 0 = y 0 → x ≠ y → ∀ f g, ShrinksTo x f → ShrinksTo y g →
        Tendsto (fun j => ⟪(w : T.H), (T.field V (f j) (T.field W (g j) v) : T.H)⟫_ℂ) atTop (𝓝 (K (x, y)))

/-- **Leaf.** One field at the origin, as a form on smooth vectors. Paper: SECTORS.md, Lemma 4 (b). Owner: nobody.
Closest: `GoT.Proof.PointField`, the same statement under `SYM T`; its proof uses the bound, the spectrum and the translations only. -/
def FieldAtPoint : Prop :=
  ∀ T : Theory, Fields T → T.U.SpectrumIn forwardCone → ∀ V (v w : T.U.smooth), ∃ c : ℂ, ∀ e, ShrinksTo 0 e →
    Tendsto (fun j => ⟪(w : T.H), (T.field V (e j) v : T.H)⟫_ℂ) atTop (𝓝 c)

/-- **Leaf.** A pointwise limit of forms, each bounded in some energy norm, is bounded in one energy norm (Banach and Steinhaus on the
smooth vectors). Paper: SECTORS.md §3.3, step 1. Owner: upstream, see `WANTED.md`. Closest: `banach_steinhaus` of Mathlib, for one norm. -/
def LimitFormBounded : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H),
    U.SpectrumIn forwardCone → ∀ (A : ℕ → Module.End ℂ U.smooth) (r : U.smooth → U.smooth → ℂ),
    (∀ j, ∃ (C : ℝ) (M : ℕ), ∀ v, ‖(A j v : H)‖ ≤ C * ‖(U.energy M v : H)‖) →
    (∀ w v : U.smooth, Tendsto (fun j => ⟪(w : H), (A j v : H)⟫_ℂ) atTop (𝓝 (r w v))) →
    ∃ (C : ℝ) (M : ℕ), ∀ w v, ‖r w v‖ ≤ C * ‖(U.energy M w : H)‖ * ‖(U.energy M v : H)‖

section one

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : PoincareRep H}

/-- A bounded form that obeys an energy bound on a dense set obeys it everywhere. -/
theorem form_bound (sp : U.SpectrumIn forwardCone) {r : U.smooth → U.smooth → ℂ}
    (sl : ∀ w w' v, r (w - w') v = r w v - r w' v) (sr : ∀ w v v', r w (v - v') = r w v - r w v')
    {C : ℝ} {M : ℕ} (hr : ∀ w v, ‖r w v‖ ≤ C * ‖(U.energy M w : H)‖ * ‖(U.energy M v : H)‖)
    {A : Set U.smooth} (hA : ∀ v k, ∀ s > 0, ∃ x ∈ A, ‖(U.energy k (v - x) : H)‖ < s)
    {b : ℝ} {N : ℕ} (hb : ∀ w ∈ A, ∀ v ∈ A, ‖r w v‖ ≤ b * (‖(U.energy N w : H)‖ * ‖(U.energy N v : H)‖))
    (w v : U.smooth) : ‖r w v‖ ≤ b * (‖(U.energy N w : H)‖ * ‖(U.energy N v : H)‖) := by
  have seq (v : U.smooth) : ∃ x : ℕ → U.smooth, (∀ n, x n ∈ A) ∧
      ∀ k ≤ max M N, Tendsto (fun n => ‖(U.energy k (v - x n) : H)‖) atTop (𝓝 0) := by
    choose x hx h using fun n : ℕ => hA v (max M N) (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨x, hx, fun k hk => ?_⟩
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (energy_mono sp hk _).trans (h n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have conv {v : U.smooth} {x : ℕ → U.smooth} {k : ℕ}
      (h : Tendsto (fun n => ‖(U.energy k (v - x n) : H)‖) atTop (𝓝 0)) :
      Tendsto (fun n => ‖(U.energy k (x n) : H)‖) atTop (𝓝 ‖(U.energy k v : H)‖) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.mpr ?_ : Tendsto (fun n => (U.energy k (x n) : H)) _ _).norm
    refine h.congr fun n => ?_
    rw [map_sub, Submodule.coe_sub, norm_sub_rev]
  obtain ⟨x, hx, tx⟩ := seq v
  obtain ⟨y, hy, ty⟩ := seq w
  have lim : Tendsto (fun n => r (y n) (x n)) atTop (𝓝 (r w v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e (n) : r (y n) (x n) - r w v = -(r (w - y n) v) - r (y n) (v - x n) := by
      rw [sl, sr]; ring
    have z : Tendsto (fun n => C * ‖(U.energy M (w - y n) : H)‖ * ‖(U.energy M v : H)‖ +
        C * ‖(U.energy M (y n) : H)‖ * ‖(U.energy M (v - x n) : H)‖) atTop (𝓝 0) := by
      have := (((ty M (le_max_left _ _)).const_mul C).mul_const ‖(U.energy M v : H)‖).add
        (((conv (ty M (le_max_left _ _))).const_mul C).mul (tx M (le_max_left _ _)))
      simpa using this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) z
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add (hr _ _) (hr _ _)
  exact le_of_tendsto_of_tendsto' lim.norm
    (((conv (ty N (le_max_right _ _))).mul (conv (tx N (le_max_right _ _)))).const_mul b)
    fun n => hb _ (hy n) _ (hx n)

end one

section

open scoped LineDeriv

/-! ## Energy powers of words (Lemma 1) -/

section gen

variable {T : Theory}

theorem deriv_cpt {f : Test} (hf : HasCompactSupport f) (c : ℂ) (e : E4) : HasCompactSupport (c • ∂_{e} f : Test) := by
  have : HasCompactSupport fun x => fderiv ℝ f x e := hf.fderiv_apply ℝ e
  exact this.comp_left (g := fun z => c • z) (smul_zero c)

end gen

/-- SECTORS.md, Lemma 1. -/
theorem energyWords : EnergyWords := by
  intro T k
  have word1 (l : List (T.L × Test)) (hl : ∀ p ∈ l, HasCompactSupport p.2) : ∃ X' ∈ cpt T, ∀ F : Sector T,
      Fields F.theory → F.U.P 0 (word F l) = vec F X' := by
    induction l with
    | nil => exact ⟨0, zero_mem _, fun F hF => by
        rw [map_zero]; exact momentum_vacuum hF 0⟩
    | cons p l ih =>
      obtain ⟨X', hX', e⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      let h' : Test := -(pc 0) • ∂_{EuclideanSpace.single (0 : Fin 4) (1 : ℝ)} p.2
      have ch : HasCompactSupport h' := deriv_cpt (hl p (List.mem_cons_self ..)) _ _
      refine ⟨op p.1 p.2 X' + Finsupp.single ((p.1, h') :: l) 1, add_mem (op_mem (hl p (List.mem_cons_self ..)) hX')
        (Finsupp.single_mem_supported ℂ _ ?_), fun F hF => ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        exacts [ch, hl q (List.mem_cons_of_mem _ hq)]
      · rw [map_add, vec_op, vec_single, one_smul, ← e F hF]
        have m := LinearMap.congr_fun (momentum_field hF 0 p.1 p.2) (word F l)
        have e1 : word F (p :: l) = F.field p.1 p.2 (word F l) := by simp [word]
        have e2 : word F ((p.1, h') :: l) = F.field p.1 h' (word F l) := by simp [word]
        rw [e1, e2]
        exact eq_add_of_sub_eq' m
  have one (X : Combo T) (hX : X ∈ cpt T) : ∃ X' ∈ cpt T, ∀ F : Sector T, Fields F.theory →
      (1 + F.U.P 0) (vec F X) = vec F X' := by
    rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _] at hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨l, hl, rfl⟩ := hX
      obtain ⟨X', hX', e⟩ := word1 l hl
      refine ⟨Finsupp.single l 1 + X', add_mem (Finsupp.single_mem_supported ℂ _ hl) hX', fun F hF => ?_⟩
      change (1 + F.U.P 0) (vec F (Finsupp.single l 1)) = _
      rw [map_add, vec_single, one_smul, ← e F hF]; rfl
    | zero => exact ⟨0, zero_mem _, fun F _ => by simp⟩
    | add X Y _ _ a b =>
      obtain ⟨X', hX', a⟩ := a
      obtain ⟨Y', hY', b⟩ := b
      exact ⟨X' + Y', add_mem hX' hY', fun F hF => by rw [map_add, map_add, a F hF, b F hF, map_add]⟩
    | smul c X _ a =>
      obtain ⟨X', hX', a⟩ := a
      exact ⟨c • X', Submodule.smul_mem _ _ hX', fun F hF => by rw [map_smul, map_smul, a F hF, map_smul]⟩
  induction k with
  | zero => exact fun X hX => ⟨X, hX, fun F _ => Point.energy_zero F.U _⟩
  | succ k ih =>
    intro X hX
    obtain ⟨X1, h1, e1⟩ := ih X hX
    obtain ⟨X2, h2, e2⟩ := one X1 h1
    refine ⟨X2, h2, fun F hF => ?_⟩
    rw [← e2 F hF, ← e1 F hF, PoincareRep.energy, pow_succ']; rfl

/-! ## Test functions -/

section tests

instance : (𝓝 (0 : Test)).IsCountablyGenerated := inferInstance

instance : (uniformity Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated

instance : TopologicalSpace.PseudoMetrizableSpace Test := UniformSpace.pseudoMetrizableSpace

end tests

end

deriving instance Countable for Code

/-! ## The error of the expansion, on vectors and on words -/

section err

variable {T : Theory} (F : Sector T)

/-- `φ_V(f) φ_W(g) - c - φ_U(e)`. -/
def err (V W U : T.L) (c : ℂ) (f g e : Test) : Module.End ℂ F.U.smooth :=
  F.field V f * F.field W g - c • 1 - F.field U e

theorem err_apply (V W U : T.L) (c : ℂ) (f g e : Test) (v : F.U.smooth) :
    err F V W U c f g e v = F.field V f (F.field W g v) - c • v - F.field U e v := rfl

def errW (V W U : T.L) (c : ℂ) (f g e : Test) (X : Combo T) : Combo T :=
  op V f (op W g X) - c • X - op U e X

theorem vec_err (V W U : T.L) (c : ℂ) (f g e : Test) (X : Combo T) :
    vec F (errW V W U c f g e X) = err F V W U c f g e (vec F X) := by
  simp only [errW, err_apply, map_sub, map_smul, vec_op]

theorem errW_mem {V W U : T.L} {c : ℂ} {f g e : Test} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (he : HasCompactSupport e) {X : Combo T} (hX : X ∈ cpt T) : errW V W U c f g e X ∈ cpt T :=
  sub_mem (sub_mem (op_mem hf (op_mem hg hX)) (Submodule.smul_mem _ _ hX)) (op_mem he hX)

end err

theorem shrinks_cpt {x : E4} {f : ℕ → Test} (h : ShrinksTo x f) (j : ℕ) : HasCompactSupport (f j) :=
  (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) (h j).2.2

/-- The remainder for given labels and one constant, at one pair of points, with limits. -/
def Lim {T : Theory} {n m : ℕ} (S : T.ShortDistance n m) (F : Sector T) (V W : T.L) (p : E4 × E4)
    (r : F.U.smooth → F.U.smooth → ℂ) : Prop :=
  ∀ f g e : ℕ → Test, ShrinksTo p.1 f → ShrinksTo p.2 g → ShrinksTo 0 e → ∀ w v : F.U.smooth,
    Tendsto (fun j => ⟪(w : F.H), (err F V W (S.D p.1 p.2 V W) (S.c p.1 p.2 V W) (f j) (g j) (e j) v : F.H)⟫_ℂ)
      atTop (𝓝 (r w v))

/-- SECTORS.md (5), for one pair of points, one pair of labels and one pair of words. -/
theorem almost_bound (ew : EnergyWords) (loc : Localization) {T : Theory} (hT : OperatorLaws T)
    {D : Decomposition T} (hD : MixtureLaws D) {n m : ℕ} (S : T.ShortDistance n m) {V W : T.L} {C : ℝ}
    {p : E4 × E4}
    (hC : ∀ f g e : ℕ → Test, ShrinksTo p.1 f → ShrinksTo p.2 g → ShrinksTo 0 e →
      ∀ v w : T.U.smooth, ∀ s > 0, ∀ᶠ j in atTop,
        ‖⟪(w : T.H), (T.field V (f j) (T.field W (g j) v) - S.c p.1 p.2 V W • v
          - T.field (S.D p.1 p.2 V W) (e j) v : T.U.smooth)⟫_ℂ‖ ≤
        C * dist p.1 p.2 ^ S.δ * ‖(T.U.energy S.weight w : T.H)‖ * ‖(T.U.energy S.weight v : T.H)‖ + s)
    {X Y : Combo T} (hX : X ∈ cpt T) (hY : Y ∈ cpt T)
    (hl : ∀ᵐ a ∂D.μ, ∃ r, Lim S (D.F a) V W p r) :
    ∀ᵐ a ∂D.μ, ∀ r, Lim S (D.F a) V W p r → ‖r (vec (D.F a) Y) (vec (D.F a) X)‖ ≤
      (max C 0 * dist p.1 p.2 ^ S.δ) * (‖((D.F a).U.energy S.weight (vec (D.F a) Y) : (D.F a).H)‖ *
        ‖((D.F a).U.energy S.weight (vec (D.F a) X) : (D.F a).H)‖) := by
  classical
  obtain ⟨f, hf⟩ := exists_shrinks p.1
  obtain ⟨g, hg⟩ := exists_shrinks p.2
  obtain ⟨e, he⟩ := exists_shrinks 0
  obtain ⟨X', hX', eX⟩ := ew T S.weight X hX
  obtain ⟨Y', hY', eY⟩ := ew T S.weight Y hY
  let Z (j : ℕ) := errW V W (S.D p.1 p.2 V W) (S.c p.1 p.2 V W) (f j) (g j) (e j) X
  have hZ (j) : Z j ∈ cpt T := errW_mem (shrinks_cpt hf j) (shrinks_cpt hg j) (shrinks_cpt he j) hX
  let r' (a : D.Λ) : (D.F a).U.smooth → (D.F a).U.smooth → ℂ :=
    if h : ∃ r, Lim S (D.F a) V W p r then h.choose else 0
  have hr' : ∀ᵐ a ∂D.μ, Lim S (D.F a) V W p (r' a) := hl.mono fun a h => by
    simp only [r', dif_pos h]; exact h.choose_spec
  have sq := average_sq hT.fields hD.average (good_fields hD) hX'
  have sq' := average_sq hT.fields hD.average (good_fields hD) hY'
  have key := pointwise_limit (μ := D.μ)
    (u := fun j a => ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) (Z j) : (D.F a).H)⟫_ℂ)
    (r := fun a => r' a (vec (D.F a) Y) (vec (D.F a) X))
    (p := fun a => ‖(vec (D.F a) Y' : (D.F a).H)‖ ^ 2) (q := fun a => ‖(vec (D.F a) X' : (D.F a).H)‖ ^ 2)
    (B := max C 0 * dist p.1 p.2 ^ S.δ) (by positivity)
    (fun j => (average hT.fields hD.average (good_fields hD) (hZ j) hY).1) sq'.1 sq.1 (fun _ => by positivity) (fun _ => by positivity)
    (hr'.mono fun a h => by
      have := h f g e hf hg he (vec (D.F a) Y) (vec (D.F a) X)
      exact this.congr fun j => by rw [← vec_err]) ?_
  · filter_upwards [key, hr', hD.operators] with a h1 h2 h3 r hr
    have : r (vec (D.F a) Y) (vec (D.F a) X) = r' a (vec (D.F a) Y) (vec (D.F a) X) :=
      tendsto_nhds_unique (hr f g e hf hg he _ _) (h2 f g e hf hg he _ _)
    rw [this, eX _ h3.fields, eY _ h3.fields]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h1
  · intro E hE s s0
    obtain ⟨R, Re, Rf, Ri⟩ := loc T hT.fields D hD E hE
    have sqR {A A' : Combo T} (hA : A ∈ cpt T) (hA' : A' ∈ cpt T)
        (e : ∀ F : Sector T, Fields F.theory → F.U.energy S.weight (vec F A) = vec F A') :
        √(∫ a in E, ‖(vec (D.F a) A' : (D.F a).H)‖ ^ 2 ∂D.μ) =
          ‖(T.U.energy S.weight (R (vec (whole T) A)) : T.H)‖ := by
      rw [← Re, e (whole T) hT.fields]
      have n (G : Sector T) (v : G.H) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have := Ri A' hA' A' hA'
      simp only [n] at this
      rw [integral_complex_ofReal, show ⟪_, _⟫_ℂ = _ from n (whole T) (R (vec (whole T) A'))] at this
      rw [← ofReal_injective this]
      exact Real.sqrt_sq (norm_nonneg _)
    rw [sqR hY hY' eY, sqR hX hX' eX]
    filter_upwards [hC f g e hf hg he (R (vec (whole T) X)) (R (vec (whole T) Y)) s s0] with j hj
    have comm : R (vec (whole T) (Z j)) = err (whole T) V W (S.D p.1 p.2 V W) (S.c p.1 p.2 V W) (f j) (g j) (e j)
        (R (vec (whole T) X)) := by
      rw [vec_err]
      generalize vec (whole T) X = x
      change R (T.field V (f j) (T.field W (g j) x) - S.c p.1 p.2 V W • x - T.field (S.D p.1 p.2 V W) (e j) x) =
        T.field V (f j) (T.field W (g j) (R x)) - S.c p.1 p.2 V W • R x - T.field (S.D p.1 p.2 V W) (e j) (R x)
      rw [map_sub, map_sub, map_smul, Rf V _ (shrinks_cpt hf j), Rf W _ (shrinks_cpt hg j), Rf _ _ (shrinks_cpt he j)]
    have := Ri (Z j) (hZ j) Y hY
    rw [← this, comm]
    refine hj.trans ?_
    rw [mul_assoc (C * _)]
    have : C ≤ max C 0 := le_max_left _ _
    gcongr

/-! ## One good sector -/

/-- What Lemma 4 says about the error: the limits exist, are bounded forms, and depend continuously on the points. -/
theorem exists_limit (pc : ProductsConverge) (fp : FieldAtPoint) {T : Theory} {n m : ℕ} (S : T.ShortDistance n m)
    {F : Sector T} (hF : OperatorLaws F.theory) {q : ℝ} {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :
    ∃ r : E4 × E4 → F.U.smooth → F.U.smooth → ℂ,
      (∀ p : E4 × E4, p.1 0 = p.2 0 → p.1 ≠ p.2 → Lim S F V W p (r p)) ∧
      ∀ w v, ContinuousOn (fun p => r p w v) (Shape q (S.r₀ q) ∩ {p | p.1 0 = p.2 0}) := by
  choose K hK hKl using fun v w => pc F.theory hF.fields hF.locality hF.spectrum V W v w
  choose c hc using fun U => fp F.theory hF.fields hF.spectrum U
  obtain ⟨e₀, he₀⟩ := exists_shrinks 0
  let ℓ (v w : F.U.smooth) : T.L →ₗ[ℂ] ℂ :=
    { toFun := fun U => c U v w
      map_add' := fun U U' => tendsto_nhds_unique (hc (U + U') v w e₀ he₀) <| by
        refine ((hc U v w e₀ he₀).add (hc U' v w e₀ he₀)).congr fun j => ?_
        change ⟪(w : F.H), (F.field U (e₀ j) v : F.H)⟫_ℂ + ⟪(w : F.H), (F.field U' (e₀ j) v : F.H)⟫_ℂ =
          ⟪(w : F.H), (F.field (U + U') (e₀ j) v : F.H)⟫_ℂ
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, inner_add_right]
      map_smul' := fun a U => tendsto_nhds_unique (hc (a • U) v w e₀ he₀) <| by
        refine ((hc U v w e₀ he₀).const_mul a).congr fun j => ?_
        change a * ⟪(w : F.H), (F.field U (e₀ j) v : F.H)⟫_ℂ = ⟪(w : F.H), (F.field (a • U) (e₀ j) v : F.H)⟫_ℂ
        rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right] }
  refine ⟨fun p w v => K v w p - S.c p.1 p.2 V W * ⟪(w : F.H), (v : F.H)⟫_ℂ - ℓ v w (S.D p.1 p.2 V W), ?_, ?_⟩
  · intro p h0 hne f g e hf hg he w v
    have := ((hKl v w p.1 p.2 h0 hne f g hf hg).sub_const (S.c p.1 p.2 V W * ⟪(w : F.H), (v : F.H)⟫_ℂ)).sub
      (hc (S.D p.1 p.2 V W) v w e he)
    refine this.congr fun j => ?_
    rw [err_apply, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_sub_right,
      inner_smul_right]
  · intro w v
    have sub : Shape q (S.r₀ q) ∩ {p : E4 × E4 | p.1 0 = p.2 0} ⊆ {p | p.1 0 = p.2 0 ∧ p.1 ≠ p.2} :=
      fun p hp => ⟨hp.2, hp.1.1⟩
    have co := S.continuous q V hV W hW (ℓ v w)
    exact (((hK v w).mono sub).sub ((co.1.mono Set.inter_subset_left).mul continuousOn_const)).sub
      (co.2.mono Set.inter_subset_left)

theorem lim_linear {T : Theory} {n m : ℕ} {S : T.ShortDistance n m} {F : Sector T} {V W : T.L} {p : E4 × E4}
    {r : F.U.smooth → F.U.smooth → ℂ} (h : Lim S F V W p r) :
    (∀ w w' v, r (w - w') v = r w v - r w' v) ∧ ∀ w v v', r w (v - v') = r w v - r w v' := by
  obtain ⟨f, hf⟩ := exists_shrinks p.1
  obtain ⟨g, hg⟩ := exists_shrinks p.2
  obtain ⟨e, he⟩ := exists_shrinks 0
  have t := h f g e hf hg he
  constructor
  · intro w w' v
    refine tendsto_nhds_unique (t (w - w') v) ?_
    refine ((t w v).sub (t w' v)).congr fun j => ?_
    rw [← inner_sub_left]; rfl
  · intro w v v'
    refine tendsto_nhds_unique (t w (v - v')) ?_
    refine ((t w v).sub (t w v')).congr fun j => ?_
    rw [← inner_sub_right, map_sub]; rfl

theorem field_le {T : Theory} (hT : Fields T) (V : T.L) (h : Test) (k : ℕ) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ v, ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤ C * ‖(T.U.energy M v : T.H)‖ := by
  obtain ⟨N, hN⟩ := hT.field_bound V
  obtain ⟨C, s, b⟩ := hN k
  refine ⟨|C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h|, k + N, abs_nonneg _, fun v => (b h v).trans ?_⟩
  gcongr
  exact le_abs_self _

theorem err_le {T : Theory} (F : Sector T) (hF : OperatorLaws F.theory) (V W U : T.L) (c : ℂ) (f g e : Test) :
    ∃ (C : ℝ) (M : ℕ), ∀ v, ‖(err F V W U c f g e v : F.H)‖ ≤ C * ‖(F.U.energy M v : F.H)‖ := by
  have sp := hF.spectrum
  obtain ⟨C1, M1, h1, b1⟩ := field_le hF.fields V f 0
  obtain ⟨C2, M2, h2, b2⟩ := field_le hF.fields W g M1
  obtain ⟨C3, M3, h3, b3⟩ := field_le hF.fields U e 0
  refine ⟨C1 * C2 + ‖c‖ + C3, max M2 M3, fun v => ?_⟩
  have e0 (v : F.U.smooth) : F.U.energy 0 v = v := Point.energy_zero F.U v
  have m2 := energy_mono sp (le_max_left M2 M3) v
  have m3 := energy_mono sp (le_max_right M2 M3) v
  have m0 := energy_mono sp (Nat.zero_le (max M2 M3)) v
  have b1 := b1 (F.field W g v)
  have b2 := b2 v
  have b3 := b3 v
  rw [e0] at b1 b3 m0
  rw [err_apply, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_smul]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine b1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b2.trans (by gcongr)) h1
  · gcongr
  · exact b3.trans (by gcongr)

/-! ## The remainder is additive in both labels -/

section rem

variable {T : Theory} {n m : ℕ} (S : T.ShortDistance n m) (F : Sector T)

theorem err_add_left (V V' W : T.L) (x y : E4) (f g e : Test) :
    err F (V + V') W (S.D x y (V + V') W) (S.c x y (V + V') W) f g e =
      err F V W (S.D x y V W) (S.c x y V W) f g e + err F V' W (S.D x y V' W) (S.c x y V' W) f g e := by
  simp only [err, map_add, LinearMap.add_apply, add_smul, add_mul]; abel

theorem err_smul_left (a : ℂ) (V W : T.L) (x y : E4) (f g e : Test) :
    err F (a • V) W (S.D x y (a • V) W) (S.c x y (a • V) W) f g e =
      a • err F V W (S.D x y V W) (S.c x y V W) f g e := by
  simp only [err, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, smul_mul_assoc, smul_sub]

theorem err_add_right (V W W' : T.L) (x y : E4) (f g e : Test) :
    err F V (W + W') (S.D x y V (W + W')) (S.c x y V (W + W')) f g e =
      err F V W (S.D x y V W) (S.c x y V W) f g e + err F V W' (S.D x y V W') (S.c x y V W') f g e := by
  simp only [err, map_add, LinearMap.add_apply, add_smul, mul_add]; abel

theorem err_smul_right (a : ℂ) (V W : T.L) (x y : E4) (f g e : Test) :
    err F V (a • W) (S.D x y V (a • W)) (S.c x y V (a • W)) f g e =
      a • err F V W (S.D x y V W) (S.c x y V W) f g e := by
  simp only [err, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, mul_smul_comm, smul_sub]

variable {S F} {κ : ℝ}

theorem rem_combine {V W V₁ W₁ V₂ W₂ : T.L} (a b : ℂ)
    (h : ∀ x y f g e, err F V W (S.D x y V W) (S.c x y V W) f g e =
      a • err F V₁ W₁ (S.D x y V₁ W₁) (S.c x y V₁ W₁) f g e +
      b • err F V₂ W₂ (S.D x y V₂ W₂) (S.c x y V₂ W₂) f g e)
    (h₁ : Rem S F κ V₁ W₁) (h₂ : Rem S F κ V₂ W₂) : Rem S F κ V W := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine ⟨‖a‖ * C₁ + ‖b‖ * C₂, fun x y hp x0 y0 f g e hf hg he v w s s0 => ?_⟩
  set t := s / (‖a‖ + ‖b‖ + 1)
  have t0 : 0 < t := by positivity
  filter_upwards [h₁ x y hp x0 y0 f g e hf hg he v w t t0, h₂ x y hp x0 y0 f g e hf hg he v w t t0] with j k₁ k₂
  change ‖⟪(w : F.H), (err F V₁ W₁ (S.D x y V₁ W₁) (S.c x y V₁ W₁) (f j) (g j) (e j) v : F.H)⟫_ℂ‖ ≤ _ at k₁
  change ‖⟪(w : F.H), (err F V₂ W₂ (S.D x y V₂ W₂) (S.c x y V₂ W₂) (f j) (g j) (e j) v : F.H)⟫_ℂ‖ ≤ _ at k₂
  change ‖⟪(w : F.H), (err F V W (S.D x y V W) (S.c x y V W) (f j) (g j) (e j) v : F.H)⟫_ℂ‖ ≤ _
  rw [h, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_smul, inner_add_right, inner_smul_right, inner_smul_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left k₁ (norm_nonneg a))
    (mul_le_mul_of_nonneg_left k₂ (norm_nonneg b))).trans ?_
  have : (‖a‖ + ‖b‖) * t ≤ s := by
    have e : (‖a‖ + ‖b‖ + 1) * t = s := mul_div_cancel₀ _ (by positivity)
    nlinarith
  nlinarith

theorem rem_zero {V W : T.L} (h : ∀ x y f g e, err F V W (S.D x y V W) (S.c x y V W) f g e = 0) :
    Rem S F κ V W := by
  refine ⟨0, fun x y _ _ _ f g e _ _ _ v w s s0 => Eventually.of_forall fun j => ?_⟩
  change ‖⟪(w : F.H), (err F V W (S.D x y V W) (S.c x y V W) (f j) (g j) (e j) v : F.H)⟫_ℂ‖ ≤ _
  rw [h]
  simp [s0.le]

theorem rem_span {A B : Set T.L} (h : ∀ V ∈ A, ∀ W ∈ B, Rem S F κ V W) :
    ∀ V ∈ Submodule.span ℂ A, ∀ W ∈ Submodule.span ℂ B, Rem S F κ V W := by
  intro V hV W hW
  induction hV using Submodule.span_induction with
  | zero => exact rem_zero fun x y f g e => by simp [err]
  | add V V' _ _ h h' =>
    exact rem_combine 1 1 (fun x y f g e => by rw [err_add_left, one_smul, one_smul]) h h'
  | smul a V _ h =>
    exact rem_combine a 0 (fun x y f g e => by rw [err_smul_left, zero_smul, add_zero]) h h
  | mem V hV =>
    induction hW using Submodule.span_induction with
    | mem W hW => exact h V hV W hW
    | zero => exact rem_zero fun x y f g e => by simp [err]
    | add W W' _ _ h h' =>
      exact rem_combine 1 1 (fun x y f g e => by rw [err_add_right, one_smul, one_smul]) h h'
    | smul a W _ h =>
      exact rem_combine a 0 (fun x y f g e => by rw [err_smul_right, zero_smul, add_zero]) h h

end rem

/-- SECTORS.md §3. -/
theorem sectorExpansion_of_steps (ew : EnergyWords) (loc : Localization) (cw : CountableWords)
    (pc : ProductsConverge) (fp : FieldAtPoint) (lb : LimitFormBounded) : SectorExpansion := by
  classical
  refine sectorExpansion_of_rem fun T hL _ hT D hD n m S => ?_
  obtain ⟨A, cA, hA, dA⟩ := cw T hL
  have basis (n : ℕ) : ∃ B : Finset T.L, Submodule.span ℂ (B : Set T.L) = T.dim n := by
    have := hL.dim_finite n
    exact (Module.Finite.iff_fg.mp this)
  choose B hB using basis
  have inB {n V} (h : V ∈ B n) : V ∈ T.dim n := hB n ▸ Submodule.subset_span h
  -- pairs of points at time zero, and countably many of them
  let Z (q : ℕ) : Set (E4 × E4) := Shape q (S.r₀ q) ∩ {p | p.1 0 = 0 ∧ p.2 0 = 0}
  choose P cP dP using fun q => TopologicalSpace.exists_countable_dense (Z q)
  have cB (n : ℕ) : Countable (B n) := inferInstance
  have := cA.to_subtype
  have cP' (q) : Countable (P q) := (cP q).to_subtype
  choose! C hC using fun (q : ℕ) (V : T.L) (hV : V ∈ T.dim n) (W : T.L) (hW : W ∈ T.dim m) => S.remainder q V hV W hW
  have limits (a) (h : OperatorLaws (D.F a).theory) (q : ℕ) {V W} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :=
    exists_limit pc fp S h (q := q) hV hW
  have all : ∀ᵐ a ∂D.μ, ∀ (q : ℕ) (V : B n) (W : B m) (p : P q) (X Y : A) r, Lim S (D.F a) V W p.1.1 r →
      ‖r (vec (D.F a) Y) (vec (D.F a) X)‖ ≤ (max (C q V W) 0 * dist p.1.1.1 p.1.1.2 ^ S.δ) *
        (‖((D.F a).U.energy S.weight (vec (D.F a) Y) : (D.F a).H)‖ *
          ‖((D.F a).U.energy S.weight (vec (D.F a) X) : (D.F a).H)‖) := by
    simp only [ae_all_iff]
    intro q V W p X Y
    have hp := p.1.2
    refine almost_bound ew loc hT hD S (fun f g e hf hg he v w s s0 =>
      hC q V (inB V.2) W (inB W.2) _ _ hp.1 hp.2.1 hp.2.2 f g e hf hg he v w s s0) (hA X.2) (hA Y.2)
      (hD.operators.mono fun a ha => ?_)
    obtain ⟨r, hr, -⟩ := limits a ha q (inB V.2) (inB W.2)
    exact ⟨_, hr p.1.1 (hp.2.1.trans hp.2.2.symm) hp.1.1⟩
  filter_upwards [all, hD.operators] with a ha hF q
  have sp := hF.spectrum
  rw [← hB n, ← hB m]
  refine rem_span fun V hV W hW => ?_
  obtain ⟨r, hr, cr⟩ := limits a hF q (inB hV) (inB hW)
  have lim (p : Z q) := hr p.1 (p.2.2.1.trans p.2.2.2.symm) p.2.1.1
  -- all vectors, countably many points
  have b1 (p : P q) (w v : (D.F a).U.smooth) : ‖r p.1 w v‖ ≤ (max (C q V W) 0 * dist p.1.1.1 p.1.1.2 ^ S.δ) *
        (‖((D.F a).U.energy S.weight w : (D.F a).H)‖ * ‖((D.F a).U.energy S.weight v : (D.F a).H)‖) := by
    obtain ⟨f, hf⟩ := exists_shrinks p.1.1.1
    obtain ⟨g, hg⟩ := exists_shrinks p.1.1.2
    obtain ⟨e, he⟩ := exists_shrinks 0
    obtain ⟨c, M, bd⟩ := lb (D.F a).H (D.F a).U sp _ (r p.1) (fun j => err_le (D.F a) hF V W _ _ (f j) (g j) (e j))
      (lim p.1 f g e hf hg he)
    have l := lim_linear (lim p.1)
    refine form_bound sp l.1 l.2 bd (A := vec (D.F a) '' A) (fun v k s s0 => ?_) ?_ w v
    · obtain ⟨X, hX, h⟩ := dA (D.F a) hF.fields v k s s0
      exact ⟨_, ⟨X, hX, rfl⟩, h⟩
    · rintro _ ⟨Y, hY, rfl⟩ _ ⟨X, hX, rfl⟩
      exact ha q ⟨V, hV⟩ ⟨W, hW⟩ p ⟨X, hX⟩ ⟨Y, hY⟩ _ (lim p.1)
  -- all points
  have b2 (p : Z q) (w v : (D.F a).U.smooth) : ‖r p w v‖ ≤ (max (C q V W) 0 * dist p.1.1 p.1.2 ^ S.δ) *
        (‖((D.F a).U.energy S.weight w : (D.F a).H)‖ * ‖((D.F a).U.energy S.weight v : (D.F a).H)‖) := by
    have c1 : Continuous fun p : Z q => r p w v :=
      continuousOn_iff_continuous_restrict.mp ((cr w v).mono fun p hp => ⟨hp.1, hp.2.1.trans hp.2.2.symm⟩)
    have c2 : Continuous fun p : Z q => dist p.1.1 p.1.2 ^ S.δ :=
      (by fun_prop : Continuous fun p : Z q => dist p.1.1 p.1.2).rpow_const fun _ => Or.inr S.δ_pos.le
    have cl : IsClosed {p : Z q | ‖r p w v‖ ≤ (max (C q V W) 0 * dist p.1.1 p.1.2 ^ S.δ) *
        (‖((D.F a).U.energy S.weight w : (D.F a).H)‖ * ‖((D.F a).U.energy S.weight v : (D.F a).H)‖)} :=
      isClosed_le c1.norm ((continuous_const.mul c2).mul continuous_const)
    exact closure_minimal (fun p hp => b1 ⟨p, hp⟩ w v) cl (dP q p)
  refine ⟨max (C q V W) 0, fun x y hp x0 y0 f g e hf hg he v w s s0 => ?_⟩
  have b := b2 ⟨(x, y), hp, x0, y0⟩ w v
  have t := (lim ⟨(x, y), hp, x0, y0⟩ f g e hf hg he w v).norm
  filter_upwards [t.eventually_lt_const (lt_of_le_of_lt b (lt_add_of_pos_right _ s0))] with j hj
  refine (le_of_lt hj).trans (le_of_eq ?_)
  ring

/-- **C3 from its leaves.** -/
theorem sectorExpansion_of_leaves (loc : Localization) (pc : ProductsConverge) (fp : FieldAtPoint)
    (lb : LimitFormBounded) : SectorExpansion :=
  sectorExpansion_of_steps energyWords loc countableWords pc fp lb

attribute [instance] Central.meas Central.borel

end LatticeDag.Sectors
