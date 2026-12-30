import LatticeDag.Split.Charges.Scale
import LatticeDag.Split.Charges.Dil
import LatticeDag.Split.Charges.Trace

/-!
# `PowerDecay` and `LogLower` from the running of the coupling

`PowerDecay` (if there were no anomaly, the two-point function of `φ, φ̄` would be small by a power) is a proof step of the notes. Here it is proved
from the two estimates that the notes use: the flux of the dilation current (24), and the bound on small clusters (27).
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Decay

open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels LatticeDag.Action

/-! ## Core leaves -/

/-- **Leaf, core.** If `Θ` has trace zero, its dilation current acts on the charged bilinears as `x·∂ + 3 + n` with `n² = 0`.
Source: OA `overlap_supercharge_algebra_dec25.md` Lemma 3 (24) with `A = 1`, `b = 0`, and the proof of Theorem 3: "So $\Delta=3+n$ with $n^2=0$." -/
def DilationFlux (P : Programme) : Prop :=
  ∀ s : Selection P.R, Surjective (P.limit s).read → EnergyZero (P.limit s).T → ∀ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ), StrictMono q →
    StrictMono e → IsLimitA s q e ω → ∑ μ, (P.limit s).T.Θ μ μ = 0 → ∃ (U : Submodule ℂ (P.limit s).T.L) (n : Module.End ℂ (P.limit s).T.L),
      (P.limit s).T.φ ∈ U ∧ (P.limit s).T.φb ∈ U ∧ ∀ u ∈ U, u ∈ (P.limit s).T.dim 6 ∧ (P.limit s).T.par u = u ∧ n u ∈ U ∧ n (n u) = 0 ∧
        Dilates (P.limit s).T ω u ((3 : ℂ) • u + n u)

/-- **Leaf, core.** Two bilinears close to zero, beside the stress tensor at a fixed distance: the connected value is smaller than the free size
`r²` by a power. Fields have mean zero, so the value is connected.
Source: OA `overlap_supercharge_algebra_dec25.md` Proposition 1 (27): "$|\omega_\infty(F_qW)-\omega_\infty(F_q)\,\omega_\infty(W)|\le C_W\,p_q\,a_q^{14/5}$",
for `k = 2` and `W = Θ` (it needs `Chosen`: `dim 6` of the limit theory are the lattice fields of dimension 3); the note uses it in this form after (30): "at most $C_\varepsilon r^{2+14/5-\varepsilon}$". -/
def SmallCluster (P : Programme) : Prop :=
  ∀ s : Selection P.R, Surjective (P.limit s).read → EnergyZero (P.limit s).T → ∀ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ), StrictMono q →
    StrictMono e → IsLimitA s q e ω → ∃ c > (0 : ℝ), ∀ (μ ν : Fin 4), ∀ u ∈ (P.limit s).T.dim 6, ∀ u' ∈ (P.limit s).T.dim 6, ∀ h f g : Test,
      HasCompactSupport h → (0 : E4) ∉ tsupport h → SepA [f, g] →
        Pow (2 + c) fun r => ω [((P.limit s).T.Θ μ ν, h), (u, dilate r f), (u', dilate r g)]

/-- **Leaf, core.** The running of the coupling is seen in `⟨φ φ̄⟩`.
Source: OA `overlap_running_witness_dec25.md` Theorem 2 (19), first line, with `I(F)` of (18):
"$r^{-2}(\log\tfrac1r)^2\,\omega_\infty(\mathsf M_+\mathsf M_-;F_r)\to\mathfrak b\,I(F)$". Only products `F = f ⊗ g` and `z = 0`. By `Named` the scalars `φ`, `φ̄` are lattice fields; otherwise nothing is said. -/
def RunningWitness (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → ∃ b : ℂ, b ≠ 0 ∧
  ∀ V Vb, (P.limit s).read V = (P.limit s).T.φ → (P.limit s).read Vb = (P.limit s).T.φb → ∀ f g : Test, TimeOrdered ![f, g] →
    Tendsto (fun r : ℝ => ((Real.log r) ^ 2 / r ^ 2 : ℝ) * s.S 2 ![V, Vb] ![dilate r f, dilate r g]) (𝓝[>] 0)
      (𝓝 (b * ∫ x : E4 × E4, f x.1 * g x.2 / (‖x.1 - x.2‖ : ℂ) ^ 6))

/-- **Leaf, core.** The charges are not zero: some field has a variation.
Source: OA `overlap_supercharge_action_dec25.md` Theorem 4 (`a ≠ 0`); without variations `a` would have to be zero. No number occurs here, so the choice of
`a` is not concerned. -/
def ChargesAct (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → ∃ α V, (P.limit s).T.δ α V ≠ 0 ∨ (P.limit s).T.δb α V ≠ 0

/-! ## `LogLower` -/

/-- `I(F) ≠ 0` for some `F = f ⊗ g`. -/
theorem exists_integral : ∃ f g : Test, TimeOrdered ![f, g] ∧ ∫ x : E4 × E4, f x.1 * g x.2 / (‖x.1 - x.2‖ : ℂ) ^ 6 ≠ 0 := by
  let e : E4 := EuclideanSpace.single 0 (2 : ℝ)
  have e0 : e 0 = 2 := by simp [e]
  let b : ContDiffBump (0 : E4) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let b' : ContDiffBump e := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : Test := (b.hasCompactSupport.comp_left (g := Complex.ofReal) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let g : Test := (b'.hasCompactSupport.comp_left (g := Complex.ofReal) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp b'.contDiff)
  have fv (x) : f x = (b x : ℂ) := rfl
  have gv (x) : g x = (b' x : ℂ) := rfl
  have fs : tsupport f ⊆ Metric.closedBall 0 (1 / 2) := (closure_mono (support_comp_subset (g := Complex.ofReal) rfl b)).trans b.tsupport_eq.le
  have gs : tsupport g ⊆ Metric.closedBall e (1 / 2) := (closure_mono (support_comp_subset (g := Complex.ofReal) rfl b')).trans b'.tsupport_eq.le
  have co {x c : E4} (h : x ∈ Metric.closedBall c (1 / 2)) : |x 0 - c 0| ≤ 1 / 2 := by
    have := (EuclideanSpace.norm_eq (x - c)).symm ▸ (mem_closedBall_iff_norm.1 h)
    refine le_trans ?_ this
    refine Real.le_sqrt_of_sq_le ?_
    have := Finset.single_le_sum (f := fun i => ‖(x - c) i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 4))
    simpa using this
  refine ⟨f, g, ⟨fun j => ?_, fun i j h x hx y hy => ?_⟩, ?_⟩
  · fin_cases j
    · exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) fs
    · exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) gs
  · fin_cases i <;> fin_cases j <;> simp at h
    have a := abs_le.1 (co (fs hx))
    have b := abs_le.1 (co (gs hy))
    rw [e0] at b
    have z : (0 : E4) 0 = 0 := rfl
    rw [z] at a
    linarith [a.2, b.1]
  · let w : E4 × E4 → ℝ := fun x => b x.1 * b' x.2 * ((max 1 ‖x.1 - x.2‖) ^ 6)⁻¹
    have ew (x : E4 × E4) : f x.1 * g x.2 / (‖x.1 - x.2‖ : ℂ) ^ 6 = (w x : ℂ) := by
      rw [fv, gv]
      by_cases h : b x.1 = 0
      · simp [w, h]
      by_cases h' : b' x.2 = 0
      · simp [w, h']
      have p1 : x.1 ∈ Metric.closedBall (0 : E4) (1 / 2) := fs (subset_tsupport _ (by rw [mem_support, fv]; exact_mod_cast h))
      have p2 : x.2 ∈ Metric.closedBall e (1 / 2) := gs (subset_tsupport _ (by rw [mem_support, gv]; exact_mod_cast h'))
      have ne : ‖e‖ = 2 := by simp [e]
      have d : 1 ≤ ‖x.1 - x.2‖ := by
        have t1 := mem_closedBall_iff_norm.1 p1
        have t2 := mem_closedBall_iff_norm.1 p2
        rw [sub_zero] at t1
        have : ‖e‖ ≤ ‖x.1‖ + ‖x.1 - x.2‖ + ‖x.2 - e‖ := by
          calc ‖e‖ = ‖x.1 - (x.1 - x.2) - (x.2 - e)‖ := by congr 1; abel
            _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        linarith
      simp only [w, max_eq_right d]; push_cast; ring
    simp only [ew]
    rw [integral_complex_ofReal]
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    have cw : Continuous w := by
      refine ((b.continuous.comp continuous_fst).mul (b'.continuous.comp continuous_snd)).mul (Continuous.inv₀ (by fun_prop) fun x => ?_)
      positivity
    have sw : HasCompactSupport w := by
      refine ((isCompact_closedBall (0 : E4) (1 / 2)).prod (isCompact_closedBall e (1 / 2))).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => ⟨?_, ?_⟩) (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall))
      · exact fs (subset_tsupport _ (by rw [mem_support, fv]; exact_mod_cast left_ne_zero_of_mul (left_ne_zero_of_mul hx)))
      · exact gs (subset_tsupport _ (by rw [mem_support, gv]; exact_mod_cast right_ne_zero_of_mul (left_ne_zero_of_mul hx)))
    refine cw.integral_pos_of_hasCompactSupport_nonneg_nonzero sw (fun x => ?_) (x := (0, e)) ?_
    · have := b.nonneg' x.1
      have := b'.nonneg' x.2
      positivity
    · have h1 : b (0 : E4) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      have h2 : b' e = 1 := b'.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      simp only [w, h1, h2]
      positivity

variable {P : Programme} {E : Euclid P}

/-- **The leaf `LogLower`.** -/
theorem logLower_of_running (run : RunningWitness P) : LogLower P := fun s e => by
  obtain ⟨b, b0, h⟩ := run s e
  obtain ⟨f, g, o, i⟩ := exists_integral
  exact ⟨f, g, o, fun V Vb hV hVb => ⟨_, mul_ne_zero b0 i, h V Vb hV hVb f g o⟩⟩

/-! ## `a > 0` -/

theorem a_pos_of_act (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (sp : ChargeSpin P) (ca : ChargeAction P) (la : LabelAlgebra P)
    (act : ChargesAct P) (s) (e : EnergyZero (P.limit s).T) : 0 < (P.limit s).T.a := by
  by_contra n
  have B := built l c chosen s
  have z := variations_zero B.fields B.relativity (mixtureInjective_of_leaves l c chosen s) (sp s e) (ca s e) (la s e) (not_lt.1 n)
  obtain ⟨α, V, h | h⟩ := act s e
  · exact h (by rw [(z α).1]; rfl)
  · exact h (by rw [(z α).2]; rfl)

/-- **The leaf `ChargeScale`.** -/
theorem chargeScale_of_act (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) {n : Names} (named : Named P n) (dims : NameDims n)
    (sp : ChargeSpin P) (ca : ChargeAction P) (la : LabelAlgebra P) (act : ChargesAct P) : ChargeScale P := fun s e =>
  ⟨a_pos_of_act l c chosen sp ca la act s e, (dims_of_names (built l c chosen s) (named s) dims).2.2⟩

/-! ## `PowerDecay` -/

theorem timeOrdered_dilate {f g : Test} (o : TimeOrdered ![f, g]) {r : ℝ} (hr : 0 < r) : TimeOrdered ![dilate r f, dilate r g] := by
  refine ⟨fun j => ?_, fun i j h x hx y hy => ?_⟩
  · fin_cases j
    · exact dilate_compact hr (o.1 0)
    · exact dilate_compact hr (o.1 1)
  · fin_cases i <;> fin_cases j <;> simp at h
    have := o.2 0 1 (by decide) _ (dilate_support hr f hx) _ (dilate_support hr g hy)
    simp only [PiLp.smul_apply, smul_eq_mul] at this
    exact lt_of_mul_lt_mul_left this (inv_pos.2 hr).le

theorem value {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (B : Built S G o M) {ω : Word M.T.L → ℂ} (R : Rep (kernelOf G M B.onto) ω)
    (V Vb : Label) {f g : Test} (h : TimeOrdered ![f, g]) : S 2 ![V, Vb] ![f, g] = ω [(M.read V, f), (M.read Vb, g)] := by
  have s : SepA [f, g] := sepA_two.2 ⟨h.1 0, h.1 1, Set.disjoint_left.2 fun x hx hy => lt_irrefl _ (h.2 0 1 (by decide) x hx x hy)⟩
  rw [B.euclidean 2 _ _ h, two _ R _ _ s]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Fin.prod_univ_two]
  change _ * (f (x 0) * g (x 1)) = _
  by_cases z : f (x 0) * g (x 1) = 0
  · simp only [z, mul_zero]
  have lt := h.2 0 1 (by decide) _ (subset_tsupport _ (left_ne_zero_of_mul z)) _ (subset_tsupport _ (right_ne_zero_of_mul z))
  have inj : Injective x := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg (· 0) e) lt.ne | exact absurd (congrArg (· 0) e) lt.ne'
  have ord : ∀ i j : Fin 2, i < j → x i 0 < x j 0 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact lt | exact absurd h (by decide)
  rw [B.value 2 _ x ord, ← kernel_read B inj]
  congr 2
  ext j; fin_cases j <;> rfl

theorem pow_sum {c : ℝ} (F : Fin 4 → Fin 4 → ℝ → ℂ) (h : ∀ μ ν, Pow c (F μ ν)) : Pow c fun r => ∑ μ, ∑ ν, F μ ν r := by
  have four (G : Fin 4 → ℝ → ℂ) (k : ∀ μ, Pow c (G μ)) : Pow c fun r => ∑ μ, G μ r := by
    simp only [Fin.sum_univ_four]; exact (((k 0).add (k 1)).add (k 2)).add (k 3)
  exact four _ fun μ => four _ (h μ)

/-- (31): dividing by `r²`. -/
theorem scaled {T : Theory} {K : Ker T.L} (cl : Clauses T K) {ω : Word T.L → ℂ} (R : Rep K ω) (u u' : T.L) {f g : Test} (s : SepA [f, g]) {r : ℝ}
    (hr : 0 < r) {X Y : ℂ} (e : X = -2 * ω [(u, dilate r f), (u', dilate r g)] -
      (ω [(u, eul (dilate r f)), (u', dilate r g)] + ω [(u, dilate r f), (u', eul (dilate r g))]) + Y) :
    HasDerivAt (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹ * ω [(u, dilate r f), (u', dilate r g)]) ((r : ℂ)⁻¹ * (-(((r : ℂ) ^ 2)⁻¹ * Y) + ((r : ℂ) ^ 2)⁻¹ * X)) r := by
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have d1 : HasDerivAt (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹) (-(2 * (r : ℂ)) / ((r : ℂ) ^ 2) ^ 2) r := by
    have h : HasDerivAt (fun z : ℂ => z ^ 2) (2 * (r : ℂ)) (r : ℂ) := by simpa using hasDerivAt_pow 2 (r : ℂ)
    exact (h.inv (pow_ne_zero 2 r0)).comp_ofReal
  refine (d1.mul (flow cl R u u' s hr)).congr_deriv ?_
  rw [e, eul_dilate hr, eul_dilate hr]
  field_simp; ring

theorem pow_scaled {c : ℝ} {X : ℝ → ℂ} (h : Pow (2 + c) X) : Pow c fun r => ((r : ℂ) ^ 2)⁻¹ * X r := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with r h (hr : 0 < r)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ (by positivity)]
  rw [Real.rpow_add hr, Real.rpow_two] at h
  linarith

/-- **The leaf `PowerDecay`.** -/
theorem powerDecay_of_dilations (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) (cons : CurrentConserved P)
    (sp : ChargeSpin P) (ca : ChargeAction P) (la : LabelAlgebra P) (cv : CurrentVariations P) (act : ChargesAct P)
    (dil : DilationFlux P) (small : SmallCluster P) (run : RunningWitness P) : PowerDecay P := by
  intro s e0 hF hFb V Vb hV hVb f g o
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  obtain ⟨e, he, hω⟩ := ChargeWitness.exists_limitA words s B
  have R := rep_of_limit words s B strictMono_id he hω
  have L := local_of_limit l c chosen words s strictMono_id he hω
  set ω := ChargeWitness.functional (kernelOf (E.G s) (P.limit s) B.onto)
  have tr := trace_zero (la s e0) (cv s e0) (a_pos_of_act l c chosen sp ca la act s e0).ne' hF hFb
  obtain ⟨U, n, hφ, hφb, hU⟩ := dil s B.onto e0 id e ω strictMono_id he hω tr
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
    have p := pair L (cons s e0).2.2 tr (hU u hu).2.1 (hU u hu).2.2.2.2 (hU u' hu').2.2.2.2 (sd hr.1)
      (inO hr.1 hr.2.le (Set.subset_union_left.trans hD)) (inO hr.1 hr.2.le (Set.subset_union_right.trans hD))
    exact (congrArg norm p).symm.le.trans h
  have der (u u') {r : ℝ} (hr : 0 < r) : HasDerivAt (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹ * H u u' r)
      ((r : ℂ)⁻¹ * (-(((r : ℂ) ^ 2)⁻¹ * (H (n u) u' r + H u (n u') r)) + ((r : ℂ) ^ 2)⁻¹ * Y u u' r)) r := scaled cl R u u' sfg hr rfl
  have z (u u') {r : ℝ} (hr : 0 < r) : H 0 u' r = 0 ∧ H u 0 r = 0 := by
    refine ⟨w_zero L (sd hr), ?_⟩
    have := L.rules.label [(u, dilate r f)] [] 0 0 1 (dilate r g) (sd hr)
    simp only [smul_zero, add_zero, one_mul, List.singleton_append] at this
    change ω [(u, dilate r f), (0, dilate r g)] = 0
    linear_combination -this
  obtain ⟨-, -, nφ, nnφ, -⟩ := hU _ hφ
  obtain ⟨-, -, nφb, nnφb, -⟩ := hU _ hφb
  obtain ⟨b, -, hb⟩ := run s e0
  have hb := hb V Vb hV hVb f g o
  have val {r : ℝ} (hr : 0 < r) : s.S 2 ![V, Vb] ![dilate r f, dilate r g] = H (P.limit s).T.φ (P.limit s).T.φb r := by
    rw [value B R V Vb (timeOrdered_dilate o hr), hV, hVb]
  have x0 : Tendsto (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹ * H (P.limit s).T.φ (P.limit s).T.φb r) (𝓝[>] 0) (𝓝 0) := by
    have t := hb.mul (log_large.mul log_large)
    rw [mul_zero, mul_zero] at t
    refine t.congr' ?_
    filter_upwards [log_ne, self_mem_nhdsWithin] with r hl (hr : 0 < r)
    rw [val hr]
    have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    field_simp
    ring
  have key := decay γ0 (x := fun r : ℝ => ((r : ℂ) ^ 2)⁻¹ * H (P.limit s).T.φ (P.limit s).T.φb r)
    (y := fun r : ℝ => ((r : ℂ) ^ 2)⁻¹ * H (n (P.limit s).T.φ) (P.limit s).T.φb r) (z := fun r : ℝ => ((r : ℂ) ^ 2)⁻¹ * H (P.limit s).T.φ (n (P.limit s).T.φb) r)
    (w := fun r : ℝ => ((r : ℂ) ^ 2)⁻¹ * H (n (P.limit s).T.φ) (n (P.limit s).T.φb) r)
    (pow_scaled (hY hφ hφb)) (pow_scaled (hY nφ hφb)) (pow_scaled (hY hφ nφb)) (pow_scaled (hY nφ nφb))
    (fun r hr => (der _ _ hr).congr_deriv (by ring))
    (fun r hr => (der _ _ hr).congr_deriv (by rw [nnφ, (z 0 _ hr).1]; ring))
    (fun r hr => (der _ _ hr).congr_deriv (by rw [nnφb, (z _ 0 hr).2]; ring))
    (fun r hr => (der _ _ hr).congr_deriv (by rw [nnφ, nnφb, (z 0 _ hr).1, (z _ 0 hr).2]; ring)) x0
  obtain ⟨C, hC⟩ := key
  refine ⟨γ, γ0, C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with r h (hr : 0 < r)
  rw [val hr]
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ (by positivity)] at h
  rw [Real.rpow_add hr, Real.rpow_two]
  linarith

end LatticeDag.Decay
