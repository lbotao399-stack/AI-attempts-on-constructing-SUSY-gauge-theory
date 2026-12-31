import TargetReconstruction.Statements.EnergyReal
import TargetReconstruction.EnergyFloor.Compose
import TargetReconstruction.EnergyFloor.Common
import Recon.Proof.EnergyLimit

/-! The floor inputs imply the real inputs for the same partitions. Montel gives common cutoffs on which the vacuum and ratio limits with positive ratio imply energy convergence. -/

namespace TargetReconstruction
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

namespace Energy.Floor
open Recon.FamLim Recon.Family

variable {X : Model}

/-- On the open interval the lower bound for secants also bounds the derivative. -/
private theorem lower_deriv (g : X.GoodFloor) {a : ℝ}
    (low : ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → a * (y - x) ≤ (X.b i N y).re - (X.b i N x).re)
    (i N : ℕ) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi) : a ≤ (deriv (X.b i N) x).re := by
  obtain ⟨_, hC⟩ := g.coupling
  have hx' := Ioo_subset_Icc_self hx
  have hd := deriv_re (hC i N).1 (inBall g hx')
  have sub : 𝓝[>] x ≤ 𝓝[≠] x := nhdsWithin_mono x fun _ hy => ne_of_gt hy
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left sub) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] with y hxy hy
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)]
  exact low i N x hx' y hy (le_of_lt hxy)

/-- Divide the derivative of the ratio by the coupling slope and by the ratio itself. Both denominators have positive limits. -/
private theorem energy_of_seen (g : X.GoodFloor) {c : ℕ → ℕ} {i : ℕ} {D P d : ℂ → ℂ}
    (F : TendstoLocallyUniformlyOn (fun j => X.F i (c j)) D atTop (Metric.ball 0 X.R))
    (FP : TendstoLocallyUniformlyOn (fun j => X.FP i (c j)) P atTop (Metric.ball 0 X.R))
    (b : TendstoLocallyUniformlyOn (fun j => deriv (X.b i (c j))) d atTop (Metric.ball 0 X.R))
    {x H r : ℝ} (hx : x ∈ Ioo X.lo X.hi) (seen : X.Seen x i c H r) : ∃ e, X.At x i c H r e := by
  have hx' := Ioo_subset_Icc_self hx
  have mb := inBall g hx'
  obtain ⟨_, hM⟩ := g.size
  obtain ⟨_, hC⟩ := g.coupling
  obtain ⟨a, a0, low⟩ := g.rate
  have re {f : ℕ → ℂ → ℂ} {k : ℂ → ℂ} (t : TendstoLocallyUniformlyOn f k atTop (Metric.ball 0 X.R)) :
      Tendsto (fun j => (f j x).re) atTop (𝓝 (k x).re) := (Complex.continuous_re.tendsto _).comp (t.tendsto_at mb)
  have tF := seen.vacuum
  have tP := re FP
  have tb := re b
  have tF' := re (F.deriv (.of_forall fun j => (hM i _).1) Metric.isOpen_ball)
  have tP' := re (FP.deriv (.of_forall fun j => (hM i _).2.1) Metric.isOpen_ball)
  have tr := seen.ratio.congr fun j => g.ratio i (c j) x hx'
  have d0 : (d x).re ≠ 0 := (a0.trans_le (ge_of_tendsto' tb fun j => lower_deriv g low i (c j) hx)).ne'
  have lim := ((((((tP'.mul tF).sub (tP.mul tF')).div (tF.pow 2) (pow_ne_zero 2 (Real.exp_pos _).ne')).mul
    (tb.inv₀ d0)).div tr seen.pos.ne').const_mul (-(3 / (4 * Real.pi ^ 2)))).div_const (X.V i)
  refine ⟨_, seen.pos, seen.vacuum, seen.ratio, lim.congr fun j => ?_⟩
  let N := c j
  have hb : HasStrictDerivAt (fun y : ℝ => (X.b i N y).re) (deriv (X.b i N) x).re x :=
    ((((hC i N).1.analyticAt (Metric.isOpen_ball.mem_nhds mb)).contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero).real_of_complex
  have q := logDeriv_of_comp (q := X.q i N) hb (a0.trans_le (lower_deriv g low i N hx)).ne'
    ((deriv_re (hM i N).2.1 mb).div (deriv_re (hM i N).1 mb) (g.real i N x hx').2.1.ne')
    (by filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using g.ratio i N y hy)
  unfold Model.en
  rw [show c j = N from rfl, q]
  rfl

/-- Extract once for all periods and all interior couplings. -/
private theorem extract_energy (g : X.GoodFloor) (c : ℕ → ℕ) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ i, ∀ x ∈ Ioo X.lo X.hi, ∀ H r, X.Seen x i (c ∘ z) H r → ∃ e, X.At x i (c ∘ z) H r e := by
  obtain ⟨M, hM⟩ := g.size
  obtain ⟨C, hC⟩ := g.coupling
  let e : ℕ ≃ ℕ × Fin 3 := (@Denumerable.eqv _ (Classical.choice (nonempty_denumerable (ℕ × Fin 3)))).symm
  let G : ℕ × Fin 3 → ℕ → ℂ → ℂ := fun a N => ![X.F a.1 (c N), X.FP a.1 (c N), deriv (X.b a.1 (c N))] a.2
  let B : ℕ × Fin 3 → ℝ := fun a => ![Real.exp (M * X.V a.1), Real.exp (M * X.V a.1), C] a.2
  have bd : ∀ a N, DifferentiableOn ℂ (G a N) (Metric.ball 0 X.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖G a N z‖ ≤ B a := by
    rintro ⟨i, t⟩ N
    obtain ⟨f1, f2, f3⟩ := hM i (c N)
    obtain ⟨b1, b2⟩ := hC i (c N)
    fin_cases t
    · exact ⟨f1, fun z hz => (f3 z hz).1⟩
    · exact ⟨f2, fun z hz => (f3 z hz).2⟩
    · exact ⟨b1.deriv Metric.isOpen_ball, b2⟩
  obtain ⟨z, hz, h, hh⟩ := montel X.R (fun a => G (e a)) (fun a => B (e a)) g.R fun a N => bd (e a) N
  refine ⟨z, hz, fun i x hx H r seen => ?_⟩
  have k (t : Fin 3) := (hh (e.symm (i, t))).2
  simp only [e.apply_symm_apply] at k
  exact energy_of_seen g (c := c ∘ z) (i := i) (k 0) (k 1) (k 2) hx seen

end Energy.Floor

/-- Keep the same partitions and apply the old array clause after the common extraction. -/
theorem realAsksNoMore : RealAsksNoMore := by
  intro Q I
  have E := I.estimates
  have g := E.good
  have estimates : I.P.RealEstimates :=
    ⟨E.R, E.lo, E.hi, E.C₁, E.space, E.size, E.twist, E.floor, Energy.Floor.slope g, E.shift, E.sign, E.weak⟩
  refine ⟨⟨I.P, I.even, estimates, ?_⟩, rfl⟩
  intro c q hc hq
  obtain ⟨z, hz, limit⟩ := Energy.Floor.extract_energy g c
  refine ⟨z, hz, ?_⟩
  filter_upwards [I.arrays (c ∘ z) q (hc.comp hz) hq, ae_restrict_mem (s := I.P.model.window) measurableSet_Icc] with δ arrays hδ
  have hx : δ ∈ Ioo I.P.model.lo I.P.model.hi := by
    change δ ∈ Icc (I.P.model.lo + I.P.model.C₁) (I.P.model.hi - I.P.model.C₁) at hδ
    constructor <;> linarith [hδ.1, hδ.2, g.C₁]
  intro s hs H r B seen hB
  choose e he using fun m => limit (q (s m)) δ hx (H m) (r m) (seen m)
  obtain ⟨t, v, ht, hv, A⟩ := arrays s hs H r e B he hB
  exact ⟨t, v, ht, hv, e ∘ v, fun m => (he (v m)).energy.comp ht.tendsto_atTop, A⟩

end
end TargetReconstruction
