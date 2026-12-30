import LatticeDag.Split.Charges.MatrixFlow
import LatticeDag.Split.Charges.DilationParity
import LatticeDag.Split.Ring.Expansion
import LatticeDag.Split.Separate

/-!
# `PowerDecay` from the expansion of two fields

No leaf about the dimensions of the bilinears is needed. If the stress tensor `Θ` has trace zero, the current `Σ_ν x_ν Θ_μν` is conserved. Its flux around an even field of dimension at most three is
again a field, linear in the first one (`LinearDilation`). So the values of two such fields at the distance `r`, divided by `r²`, form a vector `F` with `r F' = M F + O(r^γ)`, and `M` is a fixed
matrix, made from `Δ - 3`. By `no_log` no component of `F` is `b/(log r)²` with `b ≠ 0`. This contradicts `RunningWitness`. Nothing is said about the eigenvalues of `Δ`.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Flow

open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels LatticeDag.Action LatticeDag.Decay LatticeDag.RingSplit

/-- **Leaf, routine.** If the stress tensor `Θ` is conserved with trace zero and its flux gives the derivatives, then the flux of its dilation current around an even field `u` of dimension at most
three is `x·∂u + Δu`, with one linear map `Δ`. A statement about one theory and one functional `ω` on separated words; no lattice and no limit occurs. Nothing is said about the eigenvalues of `Δ`.
Proof on paper: put `u` at the point 0. The flux through a sphere around 0 does not depend on the radius `r`. By the expansion of `u` and `Θ` (`SharpRemainder` for the dimensions 3, 4 and at most 7),
beside a family of words whose numbers cancel and which sees only fields of dimension at least 4, the flux is `O(r^δ)`, so it is zero. So the flux is a field of dimension at most `7/2`, up to a number,
which is zero beside one other field, since fields have mean zero. It is linear in `u`. The flux of `Θ` itself moves `u` from 0 to the other points of its support. `Δu` is even, because `Θ` is even
and a label is determined by its two-point functions.
It is used in place of the leaf `Decay.DilationFluxHalf`: OA `overlap_supercharge_algebra_dec25.md` Lemma 3 (24) with `A = 1`, `b = 0`, where the note also computes `Δ = 3 + n` with `n² = 0`. -/
def LinearDilation : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), NeutralExp.Base T → Clauses T K → Rep K ω → WardLabels.Local T ω →
  (∀ V, (∀ (W : T.L) (g h : Test), SepA [g, h] → ω [(V, g), (W, h)] = 0) → V = 0) → SharpRemainder T ω 6 8 14 →
  (∀ ν, Ward T ω (fun μ => T.Θ μ ν) (T.der ν)) → (∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) → ∑ μ, T.Θ μ μ = 0 → (∀ μ ν, T.Θ μ ν ∈ T.dim 8 ∧ T.par (T.Θ μ ν) = T.Θ μ ν) →
  ∃ Δ : Module.End ℂ T.L, ∀ u ∈ T.dim 6, T.par u = u → Δ u ∈ T.dim 7 ∧ T.par (Δ u) = Δ u ∧ Dilates T ω u (Δ u)

/-- If `Θ` has trace zero, its dilation current acts on the even fields of dimension at most three as `x·∂ + Δ` with one linear map `Δ`. Not a leaf: `dilationAct_of_linear`. -/
def DilationAct (P : Programme) : Prop :=
  ∀ s : Selection P.R, Surjective (P.limit s).read → EnergyZero (P.limit s).T → ∀ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ), StrictMono q →
    StrictMono e → IsLimitA s q e ω → ∑ μ, (P.limit s).T.Θ μ μ = 0 → ∃ Δ : Module.End ℂ (P.limit s).T.L, ∀ u ∈ (P.limit s).T.dim 6, (P.limit s).T.par u = u →
      Δ u ∈ (P.limit s).T.dim 6 ∧ (P.limit s).T.par (Δ u) = Δ u ∧ Dilates (P.limit s).T ω u (Δ u)

variable {P : Programme} {E : Euclid P}

theorem dim_even (parity : OneMap.ParityOfLabels P) {S : Schwinger} {G : Points} {o : Ops} (s : Selection P.R) (B : Built S G o (P.limit s)) {V : (P.limit s).T.L}
    (h : V ∈ (P.limit s).T.dim 7) (p : (P.limit s).T.par V = V) : V ∈ (P.limit s).T.dim 6 := by
  rw [B.dim] at h ⊢
  obtain ⟨V, hV, rfl⟩ := h
  -- the even part of the label
  have hW : V + Symmetry.lpar V ∈ Label.dim 7 := add_mem hV (Symmetry.lpar_dim hV)
  have := evenDim _ hW (by rw [map_add, Symmetry.lpar_lpar, add_comm])
  refine ⟨(1 / 2 : ℂ) • (V + Symmetry.lpar V), Submodule.smul_mem _ _ this, ?_⟩
  rw [map_smul, map_add, parity s V, p, ← two_smul ℂ, smul_smul]; norm_num

/-- `DilationAct` for the limit theories. The physics is in `ExpansionBound` and `StressWard`. -/
theorem dilationAct_of_linear (dil : LinearDilation) (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) (cons : CurrentConserved P)
    (parity : OneMap.ParityOfLabels P) (sc : ChargeScale P) (la : LabelAlgebra P) (sp : ChargeSpin P) (ch : ChiralLabels P) (cv : CurrentVariations P)
    (expand : ExpansionBound P) (stress : StressWard P) : DilationAct P := by
  intro s onto e0 q e ω hq he hω tr
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  have R := rep_of_limit words s B hq he hω
  have a0 : ((P.limit s).T.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sc s e0).a_pos.ne'
  have Θd := Θ_dim a0 B.spaces.der_dim (sc s e0).δ_dim (ch s e0).R_dim
    (fun μ α => (J_dim (sc s e0).δ_dim (ch s e0).φ_dim (ch s e0).R_dim (cv s e0).δR (cv s e0).δbR μ α).1) (cv s e0).δbJ
  obtain ⟨Δ, h⟩ := dil _ _ ω { B.spaces, B.rotations, B.fields with spectrum := B.relativity.spectrum, field_injective := mixtureInjective_of_leaves l c chosen s } cl R
    (local_of_limit l c chosen words s hq he hω) (fun V z => Split.pair_separates (l.points s) (l.rot s) B R z)
    (expand s onto e0 q e ω hq he hω 6 8 14 (by decide) (by decide)) (stress s onto e0 q e ω hq he hω) (cons s e0).2.2 tr
    fun μ ν => ⟨Θd μ ν, stressEven _ a0 (la s e0) (sp s e0) (ch s e0) (cv s e0) μ ν⟩
  exact ⟨Δ, fun u hu pu => ⟨dim_even parity s B (h u hu pu).1 (h u hu pu).2.1, (h u hu pu).2⟩⟩

/-- `PowerDecay` from `DilationAct`, `SmallCluster` and `RunningWitness`. -/
theorem powerDecay_of_act (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) (cons : CurrentConserved P)
    (sp : ChargeSpin P) (ca : ChargeAction P) (la : LabelAlgebra P) (ch : ChiralLabels P) (cv : CurrentVariations P) (act : ChargesAct P)
    (dil : DilationAct P) (small : SmallCluster P) (run : RunningWitness P) : PowerDecay P := by
  intro s e0 hF hFb
  exfalso
  obtain ⟨b, b0, run⟩ := run s e0
  obtain ⟨f, g, o, ne⟩ := Decay.exists_integral
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  obtain ⟨e, he, hω⟩ := ChargeWitness.exists_limitA words s B
  have R := rep_of_limit words s B strictMono_id he hω
  have L := local_of_limit l c chosen words s strictMono_id he hω
  set ω := ChargeWitness.functional (kernelOf (E.G s) (P.limit s) B.onto)
  have tr := trace_zero (la s e0) (cv s e0) (a_pos_of_act l c chosen sp ca la act s e0).ne' hF hFb
  obtain ⟨Δ, hΔ⟩ := dil s B.onto e0 id e ω strictMono_id he hω tr
  -- the even fields of dimension at most three
  let U : Submodule ℂ (P.limit s).T.L := (P.limit s).T.dim 6 ⊓ LinearMap.ker ((P.limit s).T.par - LinearMap.id)
  have mU {u} : u ∈ U ↔ u ∈ (P.limit s).T.dim 6 ∧ (P.limit s).T.par u = u := by
    simp only [U, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  let n : Module.End ℂ (P.limit s).T.L := Δ - (3 : ℂ) • LinearMap.id
  have en (u) : (3 : ℂ) • u + n u = Δ u := by simp [n]
  have hU : ∀ u ∈ U, u ∈ (P.limit s).T.dim 6 ∧ (P.limit s).T.par u = u ∧ n u ∈ U ∧ Dilates (P.limit s).T ω u ((3 : ℂ) • u + n u) := fun u hu => by
    obtain ⟨h1, h2⟩ := mU.1 hu
    obtain ⟨h3, h4, h5⟩ := hΔ u h1 h2
    refine ⟨h1, h2, ?_, by rwa [en]⟩
    exact Submodule.sub_mem _ (mU.2 ⟨h3, h4⟩) (Submodule.smul_mem _ _ hu)
  obtain ⟨γ, γ0, hc⟩ := small s B.onto e0 id e ω strictMono_id he hω
  have sfg : SepA [f, g] := sepA_two.2 ⟨o.1 0, o.1 1, Set.disjoint_left.2 fun x hx hy => lt_irrefl _ (o.2 0 1 (by decide) x hx x hy)⟩
  have sd {r : ℝ} (hr : 0 < r) : SepA [dilate r f, dilate r g] := by
    obtain ⟨a, b, d⟩ := sepA_two.1 sfg
    exact sepA_two.2 ⟨dilate_compact hr a, dilate_compact hr b, dilate_disjoint hr d⟩
  -- a cutoff that is one on the unit ball
  obtain ⟨F, cF, -, oF, -⟩ := GoT.Band.exists_cutoff (isCompact_closedBall (0 : E4) 1) isOpen_univ (Set.subset_univ _)
  obtain ⟨O, hO, bO, one⟩ := eventually_nhdsSet_iff_exists.1 oF
  have zero (μ ν) : (0 : E4) ∉ tsupport (xT ν (partialT μ F)) := fun h =>
    Set.disjoint_left.1 (partial_away (μ := μ) hO one) (xT_support _ _ h) (bO (Metric.mem_closedBall_self zero_le_one))
  have cx (μ ν) : HasCompactSupport (xT ν (partialT μ F)) :=
    cF.of_isClosed_subset (isClosed_tsupport _) ((xT_support _ _).trans (partial_support _ _))
  let X (u u' : (P.limit s).T.L) : ℝ → ℂ := fun r => ∑ μ, ∑ ν, ω [((P.limit s).T.Θ μ ν, xT ν (partialT μ F)), (u, dilate r f), (u', dilate r g)]
  let H (u u' : (P.limit s).T.L) : ℝ → ℂ := fun r => ω [(u, dilate r f), (u', dilate r g)]
  have hX {u u'} (hu : u ∈ U) (hu' : u' ∈ U) : Pow (2 + γ) (X u u') :=
    pow_sum (fun μ ν r => ω [((P.limit s).T.Θ μ ν, xT ν (partialT μ F)), (u, dilate r f), (u', dilate r g)])
      fun μ ν => hc μ ν u (hU u hu).1 u' (hU u' hu').1 _ f g (cx μ ν) (zero μ ν) sfg
  -- the supports are in the unit ball for small `r`; for the other `r` the error is defined by the equation
  obtain ⟨D, D1, hD⟩ : ∃ D : ℝ, 1 ≤ D ∧ tsupport f ∪ tsupport g ⊆ Metric.closedBall 0 D := by
    obtain ⟨D, h⟩ := ((o.1 0 : IsCompact (tsupport f)).union (o.1 1 : IsCompact (tsupport g))).isBounded.subset_closedBall (0 : E4)
    exact ⟨max D 1, le_max_right _ _, h.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  have inO {r : ℝ} (hr : 0 < r) (hD' : r ≤ D⁻¹) {k : Test} (hk : tsupport k ⊆ Metric.closedBall (0 : E4) D) : Cut (dilate r k) F := by
    refine ⟨cF, O, hO, fun x hx => bO ?_, one⟩
    have h := mem_closedBall_zero_iff.1 (hk (dilate_support hr k hx))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr] at h
    rw [mem_closedBall_zero_iff]
    refine h.trans ?_
    calc r * D ≤ D⁻¹ * D := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  let Y (u u' : (P.limit s).T.L) : ℝ → ℂ := fun r => -2 * H u u' r -
      (ω [(u, eul (dilate r f)), (u', dilate r g)] + ω [(u, dilate r f), (u', eul (dilate r g))]) + (H (n u) u' r + H u (n u') r)
  have hY {u u'} (hu : u ∈ U) (hu' : u' ∈ U) : Pow (2 + γ) (Y u u') := by
    obtain ⟨C, h⟩ := hX hu hu'
    refine ⟨C, ?_⟩
    filter_upwards [h, Ioo_mem_nhdsGT (show (0 : ℝ) < D⁻¹ by positivity)] with r h hr
    have p := pair L (cons s e0).2.2 tr (hU u hu).2.1 (hU u hu).2.2.2 (hU u' hu').2.2.2 (sd hr.1)
      (inO hr.1 hr.2.le (Set.subset_union_left.trans hD)) (inO hr.1 hr.2.le (Set.subset_union_right.trans hD))
    exact (congrArg norm p).symm.le.trans h
  have der (u u') {r : ℝ} (hr : 0 < r) : HasDerivAt (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹ * H u u' r)
      ((r : ℂ)⁻¹ * (-(((r : ℂ) ^ 2)⁻¹ * (H (n u) u' r + H u (n u') r)) + ((r : ℂ) ^ 2)⁻¹ * Y u u' r)) r := scaled cl R u u' sfg hr rfl
  -- two-point words are bilinear and there are finitely many fields
  haveI : FiniteDimensional ℂ U := by
    haveI := B.spaces.dim_finite 6
    exact Submodule.finiteDimensional_of_le (inf_le_left : U ≤ _)
  let β := Module.finBasis ℂ U
  let ι := Fin (Module.finrank ℂ U)
  have left {u' r} (hr : 0 < r) (u v) (k : ℂ) : H (k • u + v) u' r = k * H u u' r + H v u' r := L.rules.label [] [(u', dilate r g)] u v k (dilate r f) (sd hr)
  have right {u r} (hr : 0 < r) (u' v) (k : ℂ) : H u (k • u' + v) r = k * H u u' r + H u v r := by
    simpa using L.rules.label [(u, dilate r f)] [] u' v k (dilate r g) (sd hr)
  have z1 {u' r} (hr : 0 < r) : H 0 u' r = 0 := by have := left (u' := u') hr 0 0 1; simp at this; exact this
  have z2 {u r} (hr : 0 < r) : H u 0 r = 0 := by have := right (u := u) hr 0 0 1; simp at this; exact this
  have sum1 {u' r} (hr : 0 < r) (a : ι → ℂ) (w : ι → (P.limit s).T.L) (t : Finset ι) : H (∑ k ∈ t, a k • w k) u' r = ∑ k ∈ t, a k * H (w k) u' r := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using z1 hr
    | insert i t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, left hr, ih]
  have sum2 {u r} (hr : 0 < r) (a : ι → ℂ) (w : ι → (P.limit s).T.L) (t : Finset ι) : H u (∑ k ∈ t, a k • w k) r = ∑ k ∈ t, a k * H u (w k) r := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using z2 hr
    | insert i t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, right hr, ih]
  have rep (u) (hu : u ∈ U) : u = ∑ k, β.repr ⟨u, hu⟩ k • (β k : (P.limit s).T.L) := by
    have := congrArg Subtype.val (β.sum_repr ⟨u, hu⟩)
    simpa using this.symm
  let m (i k : ι) : ℂ := β.repr ⟨n (β i), (hU _ (β i).2).2.2.1⟩ k
  have hm (i) : n (β i) = ∑ k, m i k • (β k : (P.limit s).T.L) := rep _ _
  let F' : ℝ → ι × ι → ℂ := fun r p => ((r : ℂ) ^ 2)⁻¹ * H (β p.1) (β p.2) r
  let Er : ℝ → ι × ι → ℂ := fun r p => ((r : ℂ) ^ 2)⁻¹ * Y (β p.1) (β p.2) r
  let M : (ι × ι → ℂ) →ₗ[ℂ] (ι × ι → ℂ) :=
    { toFun := fun x p => -(∑ k, m p.1 k * x (k, p.2) + ∑ k, m p.2 k * x (p.1, k))
      map_add' := fun x y => by funext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun a x => by
        funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg, mul_add, Finset.mul_sum]
        congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by ring }
  have hE : ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖Er r‖ ≤ C * r ^ γ := by
    choose C hC using fun p : ι × ι => pow_scaled (hY (β p.1).2 (β p.2).2)
    refine ⟨∑ p, |C p|, ?_⟩
    filter_upwards [eventually_all.2 hC, self_mem_nhdsWithin] with r h (hr : 0 < r)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (h p).trans ?_
    gcongr
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |C p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p))
  have hF' : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt F' ((r⁻¹ : ℝ) • (LinearMap.toContinuousLinearMap M (F' r) + Er r)) r := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine hasDerivAt_pi.2 fun p => (der (β p.1) (β p.2) hr).congr_deriv ?_
    rw [hm, hm, sum1 hr, sum2 hr]
    simp only [Pi.smul_apply, Pi.add_apply, LinearMap.coe_toContinuousLinearMap', M, LinearMap.coe_mk, AddHom.coe_mk, F', Er, Complex.real_smul, Complex.ofReal_inv]
    congr 2
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨C, hE⟩ := hE
  -- the component `φ φ̄`
  have hφ := mU.2 ⟨(ch s e0).φ_dim.1, ((ch s e0).φ_scalar _).1⟩
  have hφb := mU.2 ⟨(ch s e0).φ_dim.2, ((ch s e0).φ_scalar _).2⟩
  let ℓ : (ι × ι → ℂ) →ₗ[ℂ] ℂ := ∑ i, ∑ j, (β.repr ⟨_, hφ⟩ i * β.repr ⟨_, hφb⟩ j) • LinearMap.proj (i, j)
  have hℓ {r : ℝ} (hr : 0 < r) : ℓ (F' r) = ((r : ℂ) ^ 2)⁻¹ * H (P.limit s).T.φ (P.limit s).T.φb r := by
    have e : H (P.limit s).T.φ (P.limit s).T.φb r = ∑ i, β.repr ⟨_, hφ⟩ i * ∑ j, β.repr ⟨_, hφb⟩ j * H (β i) (β j) r := by
      conv_lhs => rw [rep _ hφ, rep _ hφb]
      refine (sum1 hr _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [← sum2 hr]
    have lv (x) : ℓ x = ∑ i, ∑ j, β.repr ⟨_, hφ⟩ i * β.repr ⟨_, hφb⟩ j * x (i, j) := by
      simp only [ℓ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rfl
    rw [e, lv]
    simp only [F', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨V, hV⟩ := B.onto (P.limit s).T.φ
  obtain ⟨Vb, hVb⟩ := B.onto (P.limit s).T.φb
  refine mul_ne_zero b0 ne (no_log (LinearMap.toContinuousLinearMap M) (LinearMap.toContinuousLinearMap ℓ) γ0 hE hF' ((run V Vb hV hVb f g o).congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [value B R V Vb (timeOrdered_dilate o hr), hV, hVb, LinearMap.coe_toContinuousLinearMap', hℓ hr]
  push_cast; ring

end LatticeDag.Flow
