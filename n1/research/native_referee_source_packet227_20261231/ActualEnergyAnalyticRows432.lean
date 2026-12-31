import ChargeCalibration.Realization
import ActualGrowthDenseExtension432
import ActualCauchyCoefficient432
import Mathlib.Tactic.FinCases

/-! Actual finite AP/P derivative identity on the coupling disk, with
the same original normalization w. No derivative of w is required:
the scalar cancels in the ratio before differentiation. -/
namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy

private theorem disk_ratio {fam : CouplingFamily} (S : Disk fam)
    (i N : ℕ) {x : ℝ} (hx : x ∈ fam.I) :
    ratio ((fam.tr x).size i N) ((fam.tr x).β i N) =
      (S.FP i N x).re / (S.F i N x).re := by
  rw [S.F_eq i N x hx, S.FP_eq i N x hx, Complex.ofReal_re, Complex.ofReal_re,
    mul_div_mul_left _ _ (Real.exp_pos _).ne', (ZA_eq fam x i N).2]
  rfl

/-- Actual finite ratio logarithmic derivative expressed in terms of
the literal analytic AP/P continuations and actual bare speed. -/
theorem actual_energy_analytic_rows {fam : CouplingFamily} {S : Disk fam}
    (hsize : PartitionSize S) (hcar : CouplingRate S)
    {δ : ℝ} (hδ : δ ∈ Ioo fam.lo fam.hi) (i N : ℕ)
    (hP : (S.FP i N δ).re ≠ 0) :
    energy (fam.tr δ) i N =
      -(3 / (4 * Real.pi^2)) *
      (((deriv (S.FP i N) (δ:ℂ)).re / (S.FP i N δ).re -
        (deriv (S.F i N) (δ:ℂ)).re / (S.F i N δ).re) /
        (deriv (S.b i N) (δ:ℂ)).re) / (S.L i)^4 := by
  obtain ⟨_, hsz⟩ := hsize
  obtain ⟨_, hbc⟩ := hcar
  have hm := on_disk S (Ioo_subset_Icc_self hδ)
  have hF := (((hsz i N).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hm)).hasDerivAt.real_of_complex)
  have hFP := (((hsz i N).2.1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hm)).hasDerivAt.real_of_complex)
  have hA : 0 < (S.F i N δ).re := by
    rw [S.F_eq i N δ (Ioo_subset_Icc_self hδ),Complex.ofReal_re]
    exact mul_pos (Real.exp_pos _) (ZA_eq fam δ i N).1
  have hs := speed_derivative hcar hδ i N
  have hbD := (((hbc i N).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hm)).hasDerivAt.real_of_complex)
  have hbeta : (fun t => (fam.tr t).β i N) =ᶠ [𝓝 δ] (fun t:ℝ => (S.b i N t).re) := by
    filter_upwards [Icc_mem_nhds hδ.1 hδ.2] with t ht
    rw [S.b_eq i N t ht,Complex.ofReal_re]
  have hv : speed fam δ i N = (deriv (S.b i N) (δ:ℂ)).re :=
    hs.unique (hbD.congr_of_eventuallyEq hbeta)
  obtain ⟨v,hv0,hfloor⟩ := speed_floor hcar
  have hvne : speed fam δ i N ≠ 0 := (hv0.trans_le (hfloor δ hδ i N)).ne'
  let n := (fam.tr δ).size i N
  letI : NeZero n := inferInstanceAs (NeZero ((fam.tr δ).size i N))
  have hsame : (fun t : ℝ => ratio n ((fam.tr t).β i N)) =ᶠ [𝓝 δ]
      (fun t : ℝ => (S.FP i N t).re / (S.F i N t).re) := by
    filter_upwards [Icc_mem_nhds hδ.1 hδ.2] with t ht
    rw [show ratio n = ratio ((fam.tr t).size i N) from ratio_congr (size_common fam δ t i N)]
    exact disk_ratio S i N ht
  have hderQ := (hFP.div hF hA.ne').congr_of_eventuallyEq hsame
  have hderR := (ratio_derivative n ((fam.tr δ).β i N)
    (positive_plain fam δ i N).ne').comp δ hs
  have hEq := hderR.unique hderQ
  change -sample (fam.tr δ) i N * speed fam δ i N =
      ((deriv (S.FP i N) (δ:ℂ)).re * (S.F i N δ).re -
        (S.FP i N δ).re * (deriv (S.F i N) (δ:ℂ)).re) /
        (S.F i N δ).re^2 at hEq
  rw [finite_energy, disk_ratio S i N (Ioo_subset_Icc_self hδ),
    ← hv, ← fam.side_common fam.lo δ]
  have hsample : sample (fam.tr δ) i N =
      -(((deriv (S.FP i N) (δ:ℂ)).re * (S.F i N δ).re -
        (S.FP i N δ).re * (deriv (S.F i N) (δ:ℂ)).re) /
        (S.F i N δ).re^2) / speed fam δ i N := by
    apply (eq_div_iff hvne).mpr
    linarith only [hEq]
  rw [hsample]
  have hV : S.L i ≠ 0 := (side_pos fam.lo i).ne'
  field_simp [hA.ne', hP, hvne, hV, Real.pi_ne_zero]
  <;> ring

end ChargeCalibration

#print axioms ChargeCalibration.actual_energy_analytic_rows

namespace ChargeCalibration
open Filter Topology Set Metric LatticeGap LatticeDag.Energy

/-- Five actual analytic rows, all from one disk and cutoff. The
unbounded bare coupling itself does not enter. -/
noncomputable def analyticRoster {fam : CouplingFamily} (S : Disk fam)
    (i N : ℕ) (t : Fin 5) : ℂ → ℂ :=
  if t = 0 then S.F i N else
  if t = 1 then S.FP i N else
  if t = 2 then deriv (S.F i N) else
  if t = 3 then deriv (S.FP i N) else deriv (S.b i N)

/-- Direct specialization of coefficient compactness to the actual
finite family. Continuous real limits on a neighborhood of every
interior coupling, simultaneously along a single refinement. -/
theorem actual_roster_selection {fam : CouplingFamily} {S : Disk fam}
    (hs : PartitionSize S) (hv : CouplingRate S) (i : ℕ)
    (c : ℕ → ℕ) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ L : Fin 5 → ℝ → ℝ,
      (∀ t, ∀ δ ∈ Ioo fam.lo fam.hi, ContinuousAt (L t) δ) ∧
      ∀ t δ, δ ∈ Ioo fam.lo fam.hi →
        Tendsto (fun N => (analyticRoster S i (c (j N)) t δ).re) atTop (𝓝 (L t δ)) := by
  obtain ⟨M,hM⟩ := hs
  obtain ⟨B,hB⟩ := hv
  let f : ℕ → Fin 5 → ℂ → ℂ := fun N t => analyticRoster S i (c N) t
  let C : ℝ := max (Real.exp (M * S.L i^4))
    (max (Real.exp (M*S.L i^4)/(S.R/4)) (max B 0))
  have hC : 0 ≤ C := le_trans (Real.exp_pos _).le (le_max_left _ _)
  have hsmall : ball (0:ℂ) (S.R/2) ⊆ ball 0 S.R := ball_subset_ball (by linarith [S.pos])
  have hfd : ∀ N t, DifferentiableOn ℂ (f N t) (ball 0 (S.R/2)) := by
    intro N t
    have dF := (hM i (c N)).1
    have dP := (hM i (c N)).2.1
    have db := (hB i (c N)).1
    fin_cases t
    · simpa [f,analyticRoster] using dF.mono hsmall
    · simpa [f,analyticRoster] using dP.mono hsmall
    · simpa [f,analyticRoster] using (dF.deriv isOpen_ball).mono hsmall
    · simpa [f,analyticRoster] using (dP.deriv isOpen_ball).mono hsmall
    · simpa [f,analyticRoster] using (db.deriv isOpen_ball).mono hsmall
  have hfb : ∀ N t, ∀ z ∈ ball (0:ℂ) (S.R/2), ‖f N t z‖ ≤ C := by
    intro N t z hz
    have mF := fun w hw => ((hM i (c N)).2.2 w hw).1
    have mP := fun w hw => ((hM i (c N)).2.2 w hw).2
    have dF := ActualCauchyCoefficient432.derivative_small_disk S.pos (hM i (c N)).1 mF z hz
    have dP := ActualCauchyCoefficient432.derivative_small_disk S.pos (hM i (c N)).2.1 mP z hz
    have h₁ : Real.exp (M*S.L i^4) ≤ C := le_max_left _ _
    have h₂ : Real.exp (M*S.L i^4)/(S.R/4) ≤ C :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : B ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    fin_cases t
    · simpa [f,analyticRoster] using (mF z (hsmall hz)).trans h₁
    · simpa [f,analyticRoster] using (mP z (hsmall hz)).trans h₁
    · simpa [f,analyticRoster] using dF.trans h₂
    · simpa [f,analyticRoster] using dP.trans h₂
    · simpa [f,analyticRoster] using ((hB i (c N)).2 z (hsmall hz)).trans h₃
  obtain ⟨j,hj,G,hGC,hG⟩ :=
    ActualCauchyCoefficient432.common_analytic_values f (fun _ => C) (S.R/2) (S.R/4) (3/4)
      (by positivity) (by linarith [S.pos]) (by norm_num) (by norm_num)
      (fun _ => hC) hfd hfb
  let L : Fin 5 → ℝ → ℝ := fun t x => (G t x).re
  have inside : ∀ δ ∈ Ioo fam.lo fam.hi, ‖(δ:ℂ)/((S.R/4:ℝ):ℂ)‖ < 3/4 := by
    intro δ hδ
    simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (S.lo.trans hδ.1.le),abs_of_pos (by positivity : 0 < S.R/4)]
    apply (div_lt_iff₀ (by positivity : 0 < S.R/4)).mpr
    linarith [S.hi,S.pos]
  refine ⟨j,hj,L,?_,?_⟩
  · intro t δ hδ
    have hn : {z : ℂ | ‖z/((S.R/4:ℝ):ℂ)‖ ≤ 3/4} ∈ 𝓝 (δ:ℂ) := by
      have hc : ContinuousAt (fun z : ℂ => ‖z/((S.R/4:ℝ):ℂ)‖) (δ:ℂ) :=
        (continuous_id.div_const _).norm.continuousAt
      exact (hc.eventually_lt continuousAt_const (inside δ hδ)).mono fun _ hx => hx.le
    exact Complex.continuous_re.continuousAt.comp
      (((hGC t).continuousAt hn).comp Complex.continuous_ofReal.continuousAt)
  · intro t δ hδ
    exact Complex.continuous_re.continuousAt.tendsto.comp (hG t δ (inside δ hδ).le)

end ChargeCalibration

#print axioms ChargeCalibration.actual_roster_selection

namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy

private theorem actual_speed_re {fam : CouplingFamily} {S : Disk fam}
    (hcar : CouplingRate S) {δ : ℝ} (hδ : δ ∈ Ioo fam.lo fam.hi) (i N : ℕ) :
    speed fam δ i N = (deriv (S.b i N) (δ:ℂ)).re := by
  obtain ⟨_, h⟩ := hcar
  have hb := (((h i N).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds (on_disk S (Ioo_subset_Icc_self hδ)))).hasDerivAt.real_of_complex)
  have hsame : (fun t => (fam.tr t).β i N) =ᶠ [𝓝 δ]
      (fun t:ℝ => (S.b i N t).re) := by
    filter_upwards [Icc_mem_nhds hδ.1 hδ.2] with t ht
    rw [S.b_eq i N t ht,Complex.ofReal_re]
  exact (speed_derivative hcar hδ i N).unique (hb.congr_of_eventuallyEq hsame)

private theorem disk_F_pos {fam : CouplingFamily} (S : Disk fam)
    (i N : ℕ) {x : ℝ} (hx : x ∈ fam.I) : 0 < (S.F i N x).re := by
  rw [S.F_eq i N x hx,Complex.ofReal_re]
  exact mul_pos (Real.exp_pos _) (ZA_eq fam x i N).1

/-- Actual continuation of every history's positive fixed-period
limit branch, using only common disk size, coupling derivative
and the literal lattice partition identity. -/
theorem actual_local_limit_continuation {fam : CouplingFamily} {S : Disk fam}
    (hsize : PartitionSize S) (hcar : CouplingRate S) : LocalLimitContinuation S where
  extend := by
    intro i δ hδ c hc H r e hs
    obtain ⟨j,hj,L,hLc,hL⟩ := actual_roster_selection hsize hcar i c
    let k : ℕ → ℕ := c ∘ j
    let H' : ℝ → ℝ := fun x => -(Real.log (L 0 x))/(S.L i)^4
    let r' : ℝ → ℝ := fun x => L 1 x/L 0 x
    let e' : ℝ → ℝ := fun x => -(3/(4*Real.pi^2)) *
      ((L 3 x/L 1 x-L 2 x/L 0 x)/L 4 x)/(S.L i)^4
    have hV : 0 < (S.L i)^4 := pow_pos (side_pos fam.lo i) _
    have f0 (x:ℝ) (hx:x∈Ioo fam.lo fam.hi) :
        Tendsto (fun N => (S.F i (k N) x).re) atTop (𝓝 (L 0 x)) := by
      simpa [k,analyticRoster] using hL 0 x hx
    have f1 (x:ℝ) (hx:x∈Ioo fam.lo fam.hi) :
        Tendsto (fun N => (S.FP i (k N) x).re) atTop (𝓝 (L 1 x)) := by
      simpa [k,analyticRoster] using hL 1 x hx
    have f2 (x:ℝ) (hx:x∈Ioo fam.lo fam.hi) :
        Tendsto (fun N => (deriv (S.F i (k N)) (x:ℂ)).re) atTop (𝓝 (L 2 x)) := by
      simpa [k,analyticRoster] using hL 2 x hx
    have f3 (x:ℝ) (hx:x∈Ioo fam.lo fam.hi) :
        Tendsto (fun N => (deriv (S.FP i (k N)) (x:ℂ)).re) atTop (𝓝 (L 3 x)) := by
      simpa [k,analyticRoster] using hL 3 x hx
    have f4 (x:ℝ) (hx:x∈Ioo fam.lo fam.hi) :
        Tendsto (fun N => (deriv (S.b i (k N)) (x:ℂ)).re) atTop (𝓝 (L 4 x)) := by
      simpa [k,analyticRoster] using hL 4 x hx
    have fv : Tendsto (fun N => (S.F i (k N) δ).re) atTop
        (𝓝 (Real.exp (-((S.L i)^4*H)))) := by
      apply (hs.vacuum.comp hj.tendsto_atTop).congr
      intro N
      simpa [k,Function.comp_apply] using
        (congrArg Complex.re (S.F_eq i (c (j N)) δ (Ioo_subset_Icc_self hδ))).symm
    have Aeq : L 0 δ = Real.exp (-((S.L i)^4*H)) := tendsto_nhds_unique (f0 δ hδ) fv
    have Apos : 0 < L 0 δ := by rw [Aeq]; positivity
    have fr : Tendsto (fun N => ratio ((fam.tr δ).size i (k N)) ((fam.tr δ).β i (k N)))
        atTop (𝓝 r) := hs.ratio.comp hj.tendsto_atTop
    have fp : Tendsto (fun N => (S.FP i (k N) δ).re) atTop
        (𝓝 (r * L 0 δ)) := by
      apply (fr.mul (f0 δ hδ)).congr
      intro N
      rw [disk_ratio S i (k N) (Ioo_subset_Icc_self hδ),
        div_mul_cancel₀ _ (disk_F_pos S i (k N) (Ioo_subset_Icc_self hδ)).ne']
    have Peq : L 1 δ = r * L 0 δ := tendsto_nhds_unique (f1 δ hδ) fp
    have Ppos : 0 < L 1 δ := by rw [Peq]; exact mul_pos hs.pos Apos
    obtain ⟨v,hv,hfloor⟩ := speed_floor hcar
    have Vpos (x:ℝ) (hx:x∈Ioo fam.lo fam.hi) : 0 < L 4 x := by
      apply hv.trans_le
      apply le_of_tendsto (f4 x hx)
      exact Eventually.of_forall fun N => by
        rw [← actual_speed_re hcar hx i (k N)]
        exact hfloor x hx i (k N)
    have allAt (x:ℝ) (hx:x∈Ioo fam.lo fam.hi)
        (hA:0<L 0 x) (hP:0<L 1 x) : LimitsAt S x i k (H' x) (r' x) (e' x) := by
      have hvx := Vpos x hx
      refine ⟨div_pos hP hA,?_,?_,?_⟩
      · have hnorm : Real.exp (-((S.L i)^4 * H' x)) = L 0 x := by
          unfold H'
          rw [show -((S.L i)^4 * (-Real.log (L 0 x)/(S.L i)^4)) =
            Real.log (L 0 x) by field_simp [hV.ne'] <;> ring,Real.exp_log hA]
        rw [hnorm]
        exact (f0 x hx).congr fun N => by
          rw [S.F_eq i (k N) x (Ioo_subset_Icc_self hx),Complex.ofReal_re]
      · exact ((f1 x hx).div (f0 x hx) hA.ne').congr
          (fun N => (disk_ratio S i (k N) (Ioo_subset_Icc_self hx)).symm)
      · have hpEventually : ∀ᶠ N in atTop, 0 < (S.FP i (k N) x).re :=
          (tendsto_order.1 (f1 x hx)).1 0 hP
        have raw := (((((f3 x hx).div (f1 x hx) hP.ne').sub
          ((f2 x hx).div (f0 x hx) hA.ne')).div (f4 x hx) hvx.ne').const_mul
          (-(3/(4*Real.pi^2)))).div_const ((S.L i)^4)
        apply raw.congr'
        filter_upwards [hpEventually] with N hP'
        exact (actual_energy_analytic_rows hsize hcar hx i (k N) hP'.ne').symm
    have hδBranch := allAt δ hδ Apos Ppos
    have HE : H' δ = H := by
      unfold H'
      rw [Aeq,Real.log_exp]
      field_simp [hV.ne'] <;> ring
    have RE : r' δ = r := by unfold r'; rw [Peq,mul_div_cancel_right₀ _ Apos.ne']
    have EE : e' δ = e := tendsto_nhds_unique hδBranch.energy (hs.energy.comp hj.tendsto_atTop)
    refine ⟨j,H',r',e',hj,HE,RE,EE,?_,?_,?_⟩
    · exact (((Real.continuousAt_log Apos.ne').comp (hLc 0 δ hδ)).neg.div_const _)
    · exact (((((hLc 3 δ hδ).div (hLc 1 δ hδ) Ppos.ne').sub
        ((hLc 2 δ hδ).div (hLc 0 δ hδ) Apos.ne')).div (hLc 4 δ hδ)
        (Vpos δ hδ).ne').const_mul (-(3/(4*Real.pi^2)))).div_const _
    · have hI : Ioo fam.lo fam.hi ∈ 𝓝 δ := isOpen_Ioo.mem_nhds hδ
      have hAz := continuousAt_const.eventually_lt (hLc 0 δ hδ) Apos
      have hPz := continuousAt_const.eventually_lt (hLc 1 δ hδ) Ppos
      filter_upwards [hI,hAz,hPz] with x hx ha hp
      exact allAt x hx ha hp

end ChargeCalibration

#print axioms ChargeCalibration.actual_speed_re
#print axioms ChargeCalibration.actual_local_limit_continuation

namespace ChargeCalibration
open LatticeGap LatticeDag.Energy Set

/-- Final exact DAG growth conclusion from good-coupling physical
source, with actual analytic continuation and density discharged.
The interacting calibration experiment itself remains a named input. -/
theorem energyGrowth_from_actual_good_cells {fam : CouplingFamily} {S : Disk fam}
    {n₀ M ν : ℝ} {bad : Set ℝ} (hn : 0 < n₀)
    (hsize : PartitionSize S) (hb : PartitionBound S) (hcar : CouplingRate S)
    (hbad : bad.Countable) (src : SmallCellsOn S badᶜ n₀ M ν) : EnergyGrowth S :=
  energyGrowth_from_good_couplings hn hb hcar src
    (goodApproaches_countable_exception hbad) (actual_local_limit_continuation hsize hcar)

end ChargeCalibration

#print axioms ChargeCalibration.energyGrowth_from_actual_good_cells
