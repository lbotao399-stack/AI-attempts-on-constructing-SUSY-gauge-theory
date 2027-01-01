import ChargeLimit.LimitScale

/-! Varying periods, backgrounds and normalizations for both physical one-step corrections. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Gibbs (m peak m_pos cold)
open Fluctuation (scaled)

open Fluctuation (gaugeLoop signedLoop pf)
open Asymptotic (Window)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {B w : ι → ℝ}
  {U : (i : ι) → GaugeField (n i)}

def Converges (c : SU2 → ℝ) (l : Filter ι) {n : ι → ℕ+}
    (U : (i : ι) → GaugeField (n i)) (B w : ι → ℝ) :=
  (∀ᶠ i in l, 0 < TreeHaar.density (B i) c (U i) ∧
    0 < Asymptotic.Gaussian.determinant (energy (U i))) ∧
  Tendsto (fun i => deviation (B i) c (U i) / w i) l (𝓝 0) ∧
  ((∀ᶠ i in l, 0 < pf (U i)) →
    (∀ᶠ i in l, 0 < Thermal.Signed.density (B i) c (U i)) ∧
    Tendsto (fun i => signedDeviation (B i) c (U i) / w i) l (𝓝 0))

theorem limits (hc : IsCutoff c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type*} {l : Filter ι} {n : ι → ℕ+}
    {B w : ι → ℝ} {U : (i : ι) → GaugeField (n i)},
      Tendsto B l atTop → (∀ᶠ i in l, linkSq chord (U i) < δ) →
      (∀ᶠ i in l, 0 < w i) → Tendsto (fun i => width (n i) (B i)) l (𝓝 0) →
      Tendsto (fun i => errorScale (n i) (B i) / w i) l (𝓝 0) →
      Converges c l U B w := by
  obtain ⟨δ,r,K,hd,hr,hk,h⟩ := quantitative hc
  refine ⟨δ,hd,?_⟩
  intro ι l n B w U hb hv hw hm he
  have hh := ((hb.eventually h).and (hv.and (hm.eventually (ge_mem_nhds hr)))).mono
    (fun i hi => hi.1 (U i) hi.2.1 hi.2.2)
  have hg : Tendsto (fun i => deviation (B i) c (U i) / w i) l (𝓝 0) := by
    have ht := he.const_mul K
    rw [mul_zero] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ ht
    filter_upwards [hw,hh] with i hp hi
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hi.2.2.1 hp.le
  refine ⟨hh.mono fun i hi => ⟨hi.1,hi.2.1⟩,hg,fun hp => ?_⟩
  have hs := (hh.and hp).mono fun i hi => hi.1.2.2.2 hi.2
  refine ⟨hs.mono fun i hi => hi.1,hg.congr' ?_⟩
  filter_upwards [hs] with i hi
  rw [hi.2.1]

end ChargeLimit.Saddle
