import SelectedSector.FluxMassless
import Recon.Proof.Montel

/-! Finite exceptional cutoffs at a single real coupling. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap LatticeDag.Energy
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {fam : CouplingFamily} {S : Disk fam} {k i N : ℕ}

theorem magnetic_prefix {δ : ℝ} {a : ℝ} (ha : 0 < a)
    (tail : ∀ᶠ N in atTop, a ≤ Real.exp (-S.w δ i N) * ZP fam δ i N) :
    ∃ b > 0, ∀ N, b ≤ Real.exp (-S.w δ i N) * ZP fam δ i N := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp tail
  have early : ∀ᶠ A : ℝ in atTop, ∀ N ∈ Iio n,
      Real.exp (-A) ≤ Real.exp (-S.w δ i N) * ZP fam δ i N := by
    apply (eventually_all_finite (finite_Iio n)).mpr
    intro N _
    exact Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (ge_mem_nhds (mul_pos (Real.exp_pos _) (ZP_positive fam δ i N)))
  obtain ⟨A,he,hl⟩ := (early.and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds ha))).exists
  refine ⟨_,Real.exp_pos (-A),fun N => ?_⟩
  rcases lt_or_ge N n with h|h
  · exact he N h
  · exact le_trans hl (hn N h)

theorem flux_uniform_near (size : PartitionSize S) (i : ℕ) {x : ℝ} (hx : x ∈ fam.I)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in 𝓝 x, ∀ N, ‖S.FP i N y - S.FP i N x‖ < ε ∧
      ‖S.F i N y - S.F i N x‖ < ε := by
  obtain ⟨M,hM⟩ := size
  have hR := S.pos
  have hx' : (x : ℂ) ∈ Metric.ball (0 : ℂ) S.R := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [S.lo,S.hi,hx.1,hx.2]
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball _ hx'
  have ht : Tendsto (fun y : ℝ => Real.exp (M*S.L i^4) / (r/2/2) * ‖(y:ℂ)-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (((Complex.continuous_ofReal.tendsto x).sub_const (x : ℂ)).norm.const_mul
      (Real.exp (M*S.L i^4) / (r/2/2)))
  have ht' := (Complex.continuous_ofReal.tendsto x).eventually
    (Metric.ball_mem_nhds (x : ℂ) (half_pos hr))
  filter_upwards [ht',ht.eventually (gt_mem_nhds hε)] with y hy hl N
  obtain ⟨hF,hP,h⟩ := hM i N
  have sub' : Metric.ball (x : ℂ) (2*(r/2)) ⊆ Metric.ball 0 S.R := by rwa [mul_div_cancel₀ r two_ne_zero]
  exact ⟨(Recon.Family.cauchy_lipschitz (half_pos hr) sub' hP (fun z hz => (h z hz).2) hy).trans_lt hl,
    (Recon.Family.cauchy_lipschitz (half_pos hr) sub' hF (fun z hz => (h z hz).1) hy).trans_lt hl⟩

#print axioms XuGap.SelectedSector.magnetic_prefix
#print axioms XuGap.SelectedSector.flux_uniform_near
end XuGap.SelectedSector
