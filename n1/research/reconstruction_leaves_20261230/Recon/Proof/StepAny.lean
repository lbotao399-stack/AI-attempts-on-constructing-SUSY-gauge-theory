import Recon.Stmt.Lorentz
import Recon.Proof.Boundary
import Recon.Proof.NearContinue
import Recon.Proof.PointKernels

/-! # The node `StepAny`

`K ζ` is the function with the symbol `e^{i⟨p,ζ⟩}` on the cone. Along the line `ζ c = (iσn⁰, cσn⃗)` both `∫ h(x) ⟪u, A (x + ζ, z + ζ)⟫` and
`⟪u, K(ζ) φ(h) A z⟫` are holomorphic in a strip `|im c| < δ` with `δ > 1`. At real `c` they agree by `step` and `trans`, so they agree at `c = i`.
There `ζ = iσn`, and `K (iσn) → 1` as in `Damping`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.Any
open PointK

/-- The points of `StepAny`: all are moved by `ζ`. -/
def pt {k : ℕ} (ζ : Fin 4 → ℂ) (z : Fin k → Fin 4 → ℂ) (x : E4) : Fin (k + 1) → Fin 4 → ℂ :=
  Fin.cons (fun μ => (x μ : ℂ) + ζ μ) fun j μ => z j μ + ζ μ

theorem pt_mem {k : ℕ} {ζ : Fin 4 → ℂ} (h : ζ ∈ Cone) {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tubeP k) (x : E4) : pt ζ z x ∈ tubeP (k + 1) := by
  rw [mem_tubeP] at hz
  refine mem_tubeP.mpr ⟨fun i j ij => ?_, fun j hj => ?_⟩
  · revert ij
    refine Fin.cases (fun ij => absurd ij (by simp)) (fun j ij => ?_) j
    revert ij
    refine Fin.cases (fun ij => ?_) (fun i ij => ?_) i
    · simpa [pt] using hz.2 j (by simpa using ij.symm)
    · simpa [pt] using hz.1 i j (by simpa using ij)
  · obtain rfl : j = 0 := Fin.ext hj
    simpa [pt, Cone] using h

theorem pt_cont (k : ℕ) (z : Fin k → Fin 4 → ℂ) : Continuous fun p : E4 × (Fin 4 → ℂ) => pt p.2 z p.1 := by
  refine continuous_pi fun j => Fin.cases ?_ (fun i => ?_) j <;> refine continuous_pi fun μ => ?_
  · simp only [pt, Fin.cons_zero]; fun_prop
  · simp only [pt, Fin.cons_succ]; fun_prop

theorem pt_diff {k : ℕ} (z : Fin k → Fin 4 → ℂ) (x : E4) : Differentiable ℂ fun ζ => pt ζ z x := by
  refine differentiable_pi.mpr fun j => Fin.cases ?_ (fun i => ?_) j <;> refine differentiable_pi.mpr fun μ => ?_
  · simp only [pt, Fin.cons_zero]; fun_prop
  · simp only [pt, Fin.cons_succ]; fun_prop

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H)

omit [CompleteSpace H] in
/-- A matrix element of a smeared translation is a continuous functional of the function. -/
theorem functional (u v : H) : ∃ W : Test →L[ℂ] ℂ, ∀ f, W f = ⟪u, Band.smear U f v⟫_ℂ := by
  let L : Test →ₗ[ℂ] ℂ :=
    { toFun := fun f => ⟪u, Band.smear U f v⟫_ℂ
      map_add' := fun f g => by rw [Band.smear_add, inner_add_right]
      map_smul' := fun c f => by rw [Band.smear_smul, inner_smul_right]; rfl }
  let N : Test → ℝ := fun f => ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure E4) f‖
  have cN : Continuous N := (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure E4)).continuous.norm
  have b (f : Test) : ‖L f‖ ≤ ‖u‖ * ‖v‖ * N f := by
    have e : N f = ∫ x, ‖f x‖ := by
      refine (L1.norm_eq_integral_norm _).trans (integral_congr_ae ?_)
      filter_upwards [f.coeFn_toLp 1 (volume : Measure E4)] with x hx
      exact congrArg _ hx
    have s : ‖Band.smear U f v‖ ≤ N f * ‖v‖ := by
      rw [Band.smear_apply, e]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp [norm_smul, integral_mul_const]
    calc _ ≤ ‖u‖ * ‖Band.smear U f v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (N f * ‖v‖) := by gcongr
      _ = _ := by ring
  refine ⟨⟨L, continuous_of_continuousAt_zero L ?_⟩, fun f => rfl⟩
  have t : Tendsto (fun f => ‖u‖ * ‖v‖ * N f) (𝓝 0) (𝓝 0) := by
    have := (continuous_const.mul cN : Continuous fun f => ‖u‖ * ‖v‖ * N f).tendsto (0 : Test)
    have z : N 0 = 0 := by simp only [N, map_zero, norm_zero]
    rwa [z, mul_zero] at this
  show Tendsto L (𝓝 0) (𝓝 (L 0))
  rw [map_zero]
  exact squeeze_zero_norm b t

/-- Functions with the same symbol on the cone have the same operator. -/
theorem smear_congr (sp : U.SpectrumIn forwardCone) {f g : Test} (h : ∀ p ∈ forwardCone, PoincareRep.symbol f p = PoincareRep.symbol g p) (v : H) :
    Band.smear U f v = Band.smear U g v := by
  rw [← sub_eq_zero, ← Band.smear_sub]
  have := GoT.Proof.SymbolBound H U forwardCone Band.isClosed_forwardCone sp (f - g) 0
    (fun p hp => by rw [Band.symbol_sub, h p hp, sub_self, norm_zero]) v
  exact norm_le_zero_iff.mp (by simpa using this)

/-- `Damping` for the symbols `e^{-ε l(p)}` with `0 ≤ l(p) ≤ C |p|` on the cone. -/
theorem damp (sp : U.SpectrumIn forwardCone) (κ : ℝ → Test) (l : E4 → ℝ) (D : ℝ) (D0 : 0 ≤ D) (l0 : ∀ p ∈ forwardCone, 0 ≤ l p)
    (lD : ∀ p, l p ≤ D * ‖p‖) (s : ∀ ε > 0, ∀ p ∈ forwardCone, PoincareRep.symbol (κ ε) p = ((Real.exp (-(ε * l p)) : ℝ) : ℂ)) (v : H) :
    Tendsto (fun ε => Band.smear U (κ ε) v) (𝓝[>] 0) (𝓝 v) := by
  have bound := GoT.Proof.SymbolBound
  have b (ε : ℝ) (hε : 0 < ε) (v : H) : ‖Band.smear U (κ ε) v‖ ≤ ‖v‖ := by
    have := bound H U forwardCone Band.isClosed_forwardCone sp (κ ε) 1 (fun p hp => by
      rw [s ε hε p hp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (l0 p hp)))) v
    simpa [Band.smear_apply] using this
  have sm (f : Test) (v : H) : Tendsto (fun ε => Band.smear U (κ ε) (Band.smear U f v)) (𝓝[>] 0) (𝓝 (Band.smear U f v)) := by
    obtain ⟨C, C0, hC⟩ := (Band.sym f).decay 1 0
    have e (ε : ℝ) (hε : 0 < ε) : ‖Band.smear U f v - Band.smear U (κ ε) (Band.smear U f v)‖ ≤ ε * (D * C) * ‖v‖ := by
      rw [← Band.smear_conv, ← Band.smear_sub]
      refine bound H U forwardCone Band.isClosed_forwardCone sp _ _ (fun p hp => ?_) v
      have d := hC p
      rw [norm_iteratedFDeriv_zero, Band.coe_sym, pow_one] at d
      have t0 : 0 ≤ ε * l p := mul_nonneg hε.le (l0 p hp)
      have h : PoincareRep.symbol (f - Band.conv (κ ε) f) p = ((1 - Real.exp (-(ε * l p)) : ℝ) : ℂ) * PoincareRep.symbol f p := by
        rw [Band.symbol_sub, Band.symbol_conv, s ε hε p hp]; push_cast; ring
      have a : 1 - Real.exp (-(ε * l p)) ≤ ε * l p := by linarith [Real.add_one_le_exp (-(ε * l p))]
      have a0 : 0 ≤ 1 - Real.exp (-(ε * l p)) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr t0)]
      rw [h, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg a0]
      calc _ ≤ ε * (D * ‖p‖) * ‖PoincareRep.symbol f p‖ := by gcongr; exact a.trans (by gcongr; exact lD p)
        _ = ε * D * (‖p‖ * ‖PoincareRep.symbol f p‖) := by ring
        _ ≤ ε * D * C := by gcongr
        _ = _ := by ring
    have z : Tendsto (fun ε : ℝ => ε * (D * C) * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => ε * (D * C) * ‖v‖ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have := squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with ε hε using e ε hε) z
    simpa using this.const_sub (Band.smear U f v)
  have d (w : H) (hw : w ∈ Submodule.span ℂ {w : H | ∃ f v, w = Band.smear U f v}) :
      Tendsto (fun ε => Band.smear U (κ ε) w) (𝓝[>] 0) (𝓝 w) := by
    induction hw using Submodule.span_induction with
    | mem w h => obtain ⟨f, u, rfl⟩ := h; exact sm f u
    | zero => simp
    | add a b _ _ ha hb => simpa using ha.add hb
    | smul c a _ ha => simpa using ha.const_smul c
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨w, hw, h⟩ := Metric.dense_iff.mp (Energy.dense_smear U bound sp) v (r / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (d w h) (r / 3) (by positivity), self_mem_nhdsWithin] with ε h1 hε
  have a := b ε hε (v - w)
  rw [map_sub, ← dist_eq_norm, ← dist_eq_norm, dist_comm v w] at a
  have c := Metric.mem_ball.mp hw
  linarith [dist_triangle4 (Band.smear U (κ ε) v) (Band.smear U (κ ε) w) w v]

end

/-- The line of `ζ`. -/
def line (σ : ℝ) (n : E4) (c : ℂ) : Fin 4 → ℂ := Fin.cons ((σ * n 0 : ℝ) * I) fun s => c * (σ * n s.succ : ℝ)

theorem line_I (σ : ℝ) (n : E4) : line σ n I = fun μ => ((σ * n μ : ℝ) : ℂ) * I := by
  funext μ; refine Fin.cases ?_ (fun s => ?_) μ <;> simp [line, mul_comm]

theorem line_diff (σ : ℝ) (n : E4) : Differentiable ℂ (line σ n) := by
  refine differentiable_pi.mpr fun μ => Fin.cases ?_ (fun i => ?_) μ
  · simp only [line, Fin.cons_zero]; fun_prop
  · simp only [line, Fin.cons_succ]; fun_prop

/-- The line stays in the cone in a strip that contains `i`. -/
theorem line_mem {n : E4} (n0 : 0 < n 0) (hn : ∑ s : Fin 3, n s.succ ^ 2 < n 0 ^ 2) :
    ∃ δ > (1 : ℝ), ∀ σ > 0, ∀ c : ℂ, |c.im| < δ → line σ n c ∈ Cone := by
  have ct : Continuous fun δ : ℝ => δ ^ 2 * ∑ s : Fin 3, n s.succ ^ 2 := by fun_prop
  have ev := (ct.tendsto' 1 _ (by simp)).eventually_lt_const hn
  obtain ⟨δ, h, d1⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] 1, δ ∈ Set.Ioi 1)).exists
  refine ⟨δ, d1, fun σ hσ c hc => ?_⟩
  have e (s : Fin 3) : (line σ n c s.succ).im = c.im * (σ * n s.succ) := by simp [line, mul_im, -ofReal_mul]
  have e0 : (line σ n c 0).im = σ * n 0 := by simp [line, -ofReal_mul]
  simp only [Cone, Set.mem_setOf_eq, e, e0]
  refine ⟨by positivity, ?_⟩
  have q : c.im ^ 2 ≤ δ ^ 2 := by rw [← sq_abs c.im]; gcongr
  have S0 : 0 ≤ ∑ s : Fin 3, n s.succ ^ 2 := by positivity
  calc _ = σ ^ 2 * (c.im ^ 2 * ∑ s : Fin 3, n s.succ ^ 2) := by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ σ ^ 2 * (δ ^ 2 * ∑ s : Fin 3, n s.succ ^ 2) := by gcongr
    _ < σ ^ 2 * n 0 ^ 2 := by gcongr
    _ = _ := by ring

/-- The energy in the direction `n` is positive on the cone. -/
theorem dir_pos {n p : E4} (n0 : 0 < n 0) (hn : ∑ s : Fin 3, n s.succ ^ 2 < n 0 ^ 2) (hp : p ∈ forwardCone) :
    0 ≤ p 0 * n 0 - ∑ s : Fin 3, p s.succ * n s.succ := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s : Fin 3 => p s.succ) fun s => n s.succ
  have b : (∑ s : Fin 3, p s.succ * n s.succ) ^ 2 ≤ (p 0 * n 0) ^ 2 := by
    rw [mul_pow]
    exact a.trans (mul_le_mul hp.2 hn.le (by positivity) (by positivity))
  linarith [(abs_le_of_sq_le_sq' b (mul_nonneg hp.1 n0.le)).2]

theorem dir_le (n p : E4) : p 0 * n 0 - ∑ s : Fin 3, p s.succ * n s.succ ≤ (∑ μ, |n μ|) * ‖p‖ := by
  have a (μ : Fin 4) : |p μ * n μ| ≤ |n μ| * ‖p‖ := by
    rw [abs_mul, mul_comm]; gcongr; simpa using PiLp.norm_apply_le p μ
  rw [Fin.sum_univ_succ (fun μ => |n μ|), add_mul, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact add_le_add ((le_abs_self _).trans (a 0)) (Finset.sum_le_sum fun s _ => (neg_le_abs _).trans (a s.succ))

end Recon.Any

namespace Recon
open PointK Any

/-- **The node `StepAny`.** -/
theorem stepAny : StepAny := by
  intro T hT κ hκ A hA k V h ch n n0 hn z hz u
  obtain ⟨β, β1, K, hK, hR⟩ := exists_product
  obtain ⟨R, -, dR, pR⟩ := hR 1
  obtain ⟨β', β1', e'⟩ := hκ
  set ws : T.U.smooth := T.field (V 0) h (A k (fun j => V j.succ) z) with hw
  let w : T.H := ws
  obtain ⟨W, hW⟩ := functional T.U u w
  let ι : E4 ≃L[ℝ] (Fin 1 → E4) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ E4).symm
  let W' : 𝓢(Fin 1 → E4, ℂ) →L[ℂ] ℂ := W.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ι)
  have WR {ζ : Fin 4 → ℂ} (hζ : ζ ∈ Cone) : W' (R fun _ => ζ) = ⟪u, Band.smear T.U (K ζ) w⟫_ℂ := by
    rw [← hW]
    change W _ = W _
    congr 1; ext y
    change R (fun _ => ζ) (fun _ => y) = _
    rw [pR _ (single_mem hζ)]
    simp [gap_zero]
  obtain ⟨δ, d1, mem⟩ := line_mem n0 hn
  have o : IsOpen {c : ℂ | |c.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have key (σ : ℝ) (hσ : 0 < σ) : ∫ x : E4, h x * ⟪u, (A (k + 1) V (pt (line σ n I) z x) : T.H)⟫_ℂ =
      ⟪u, Band.smear T.U (K (line σ n I)) w⟫_ℂ := by
    let F : ℂ → ℂ := fun c => ∫ x : E4, ⟪u, (A (k + 1) V (pt (line σ n c) z x) : T.H)⟫_ℂ * h x
    have dF : DifferentiableOn ℂ F {c | |c.im| < δ} := fun c hc => by
      refine (holo_int volume o (fun (x : E4) c => ⟪u, (A (k + 1) V (pt (line σ n c) z x) : T.H)⟫_ℂ) ?_ (fun x => ?_) h h.continuous ch
        hc).differentiableAt.differentiableWithinAt
      · refine continuousOn_const.inner ((hA.cont (k + 1) V).comp (f := fun p : E4 × ℂ => pt (line σ n p.2) z p.1) (Continuous.continuousOn ?_)
          fun p hp => pt_mem (mem σ hσ p.2 hp.2) hz p.1)
        exact (pt_cont k z).comp (f := fun p : E4 × ℂ => (p.1, line σ n p.2)) (continuous_fst.prodMk ((line_diff σ n).continuous.comp continuous_snd))
      · exact (hA.hol (k + 1) V u).comp ((pt_diff z x).comp (line_diff σ n)).differentiableOn fun c hc => pt_mem (mem σ hσ c hc) hz x
    have dG : DifferentiableOn ℂ (fun c => W' (R fun _ => line σ n c)) {c | |c.im| < δ} :=
      (dR W').comp (f := fun c _ => line σ n c) (differentiable_pi.mpr fun _ => line_diff σ n).differentiableOn
        fun c hc => single_mem (mem σ hσ c hc)
    have m1 : |I.im| < δ := by simpa using d1
    have := Near.strip (one_pos.trans d1) dF dG (fun t => ?_) m1
    · rw [← WR (mem σ hσ I m1), ← this]
      simp only [F, mul_comm]
    have mt : line σ n t ∈ Cone := mem σ hσ t (by simpa using one_pos.trans d1)
    let a : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cons 0 fun s => t * (σ * n s.succ))
    have s0 : 0 < σ * n 0 := by positivity
    have la (μ) : line σ n t μ = (if μ = 0 then ((σ * n 0 : ℝ) : ℂ) * I else 0) + a μ := by
      refine Fin.cases ?_ (fun s => ?_) μ <;> simp [line, a, Fin.succ_ne_zero]
    have pa (x : E4) : pt (line σ n t) z x = fun j μ => (Fin.cons (up (σ * n 0) x) (upAll (σ * n 0) z) : Fin (k + 1) → Fin 4 → ℂ) j μ + a μ := by
      funext j μ
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Any.pt, Fin.cons_zero, la, up]; ring
      · simp only [Any.pt, Fin.cons_succ, la, upAll]; ring
    simp only [WR mt]
    have sK : Band.smear T.U (K (line σ n t)) w = T.U.trans a (Band.smear T.U (κ (σ * n 0)) w) := by
      rw [Band.trans_smear]
      refine smear_congr T.U hT.spectrum (g := SchwartzMap.compSubConstCLM ℂ a (κ (σ * n 0))) (fun p hp => ?_) w
      rw [hK _ mt, symbol_tr, e' _ s0, β1 p hp, β1' p hp, one_mul, one_mul, ← Complex.exp_add]
      congr 1
      simp only [ph, la, Fin.succ_ne_zero, if_true, if_false, Fin.sum_univ_three]
      push_cast
      linear_combination (p 0 * (σ * n 0) : ℂ) * I_sq
    have tr1 (v : T.H) : ⟪u, T.U.trans a v⟫_ℂ = ⟪T.U.trans (-a) u, v⟫_ℂ := by rw [Smear.trans_neg_inner, neg_neg]
    rw [sK, tr1, ← hA.step k V h ch _ s0 z hz]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ⟪u, _⟫_ℂ * h x = _
    rw [pa, ← hA.trans (k + 1) V a _ (step_mem hz x s0), tr1, mul_comm]
  have lim := damp T.U hT.spectrum (fun σ => K (line σ n I)) (fun p => p 0 * n 0 - ∑ s : Fin 3, p s.succ * n s.succ) (∑ μ, |n μ|) (by positivity)
    (fun p hp => dir_pos n0 hn hp) (dir_le n) (fun σ hσ p hp => by
      rw [hK _ (mem σ hσ I (by simpa using d1)), β1 p hp, one_mul, ofReal_exp]
      congr 1
      simp only [ph, line_I, Fin.sum_univ_three]
      push_cast
      linear_combination (σ * (p 0 * n 0 - p 1 * n 1 - p 2 * n 2 - p 3 * n 3) : ℂ) * I_sq) w
  refine ((tendsto_const_nhds (x := u)).inner lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [← key σ hσ, line_I]
  rfl

example : StepAny := stepAny

end Recon
