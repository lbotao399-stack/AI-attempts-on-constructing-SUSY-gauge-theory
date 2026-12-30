import LatticeDag.Bounds
import LatticeDag.Names
import LatticeDag.OneCoupling
import LatticeDag.XiSymmetry
import LatticeGap.Final
import LatticeGap.Xi.Ensemble

/-!
# The vacuum energy is zero

`P.VacuumEnergyZero` from leaves. "Vacuum energy" is OA `overlap_vacuum_energy_zero_dec26.md` (blob d87fb1310b), OA is
`n1/research/overlap_adjoint_20261205`. Its result holds for **almost every** coupling and along **chosen** periods. So the node is false
for a general `P`, and the choice is the visible hypothesis `Choice P.tr`.

1. `Z_P` is `LatticeGap.Magnetic.vacuum`, `Z_A` is `denominator`, both at gluino mass 0, on the same lattice and at the same bare
   coupling. `energy tr i N` is the derivative of `log (Z_P / Z_A)` in the bare coupling, divided by the volume and a universal number.
2. `choice_of_leaves`: one coupling `δ` for all periods. The order is that of OA `overlap_gap_application_dec27.md` §1: the
   cutoffs `c`; then functions of `δ` on one interval at each period; then one null set; then `δ`; then the thinned periods. The thinned
   trajectory has `Choice` and the lower bound of the vacuum that `Bounds.lean` uses.
3. `vacuumEnergyZero_of_leaves`: `Choice P.tr` gives `EnergyZero` for **every** selection. A selection takes subsequences, and the
   limits in `Choice` exist along the full sequences (`Choice.sub`).

**No circle.** The notes for `FieldNodes.PointFunctions` and `FieldNodes.Rotations` use zero energy in the form "the Euclidean flux of `J̄`
around `J` has the value 0" (Forward cone §1, Symmetry Theorem 2). This follows from `Choice P.tr` and `BoxFlux P n`, which speak only about the lattice, and not from
the node `VacuumEnergyZero` or from a flux at real time. The paper proofs of `BoxFlux` and `OddCurrents` use neither of the two leaves and
do not assume zero energy. So the order is: `Choice`, `BoxFlux`, then the leaves about the fields, then the node.
-/

noncomputable section

open scoped Topology SchwartzMap InnerProductSpace ENNReal
open MeasureTheory Filter Set GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag.FieldNodes LatticeDag.BoundsSplit LatticeDag.Xi

namespace LatticeDag.Energy

/-! ## The energy density on one lattice -/

/-- `Z_P / Z_A` on the lattice with `n` sites on an edge, at mass 0. Both are real by the notes; for `Z_A` this is merged
(`actualU2_original_denominator_real`). -/
def ratio (n : ℕ) [NeZero n] (β : ℝ) : ℝ :=
  (Magnetic.vacuum n β 0).re / (XuGap.ActualFiniteSU2OverlapU01.denominator (n := n) β 0).re

/-- The energy density on one lattice: `-(3 / 4π²) ∂_β log (Z_P / Z_A) / side⁴`. In the notes `∂_δ r = -4 ϰ 𝒱 e r`, (13), with
`ϰ = (π²/3) ∂β/∂δ`. So the limit of this number is `e`, and `δ` does not occur in it. -/
def energy (tr : Trajectory) (i N : ℕ) : ℝ :=
  -(3 / (4 * Real.pi ^ 2)) * logDeriv (ratio (tr.size i N)) (tr.β i N) / tr.side i ^ 4

/-- **Hypothesis on the trajectory, not a leaf.** At each large period `Z_P / Z_A` has a positive limit when the cutoff is removed, the
energy density has a limit, and these limits go to 0 with the period. It says nothing about spacings, sides or the side `d` of
`Xi.Auxiliary`, so it cannot contradict `Grid` or `Xi.Auxiliary`. `choice_of_leaves` proves that such trajectories exist.
The notes do not show it for every coupling or along all periods. It is about partition functions only: `BoxFlux` turns it into zero energy. -/
structure Choice (tr : Trajectory) : Prop where
  ratio : ∀ᶠ i in atTop, ∃ r > 0, Tendsto (fun N => ratio (tr.size i N) (tr.β i N)) atTop (𝓝 r)
  energy : ∃ e : ℕ → ℝ, (∀ᶠ i in atTop, Tendsto (energy tr i) atTop (𝓝 (e i))) ∧ Tendsto e atTop (𝓝 0)

/-- Further subsequences of periods and cutoffs do not change the choice. This is why it serves every `Selection`. -/
theorem Choice.sub {tr : Trajectory} (h : Choice tr) {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    Choice (tr.sub p c hp hc) where
  ratio := (hp.tendsto_atTop.eventually h.ratio).mono fun _ ⟨r, h0, h1⟩ => ⟨r, h0, h1.comp hc.tendsto_atTop⟩
  energy := by
    obtain ⟨e, h1, h2⟩ := h.energy
    exact ⟨e ∘ p, (hp.tendsto_atTop.eventually h1).mono fun _ h => h.comp hc.tendsto_atTop, h2.comp hp.tendsto_atTop⟩

/-! ## One interval of couplings -/

/-- What the notes attach to a family of couplings and one fixed sequence `c` of cutoffs. Each entry is a function of the coupling
`δ` on one interval, for each period. `e` is the energy density, `u = -𝒱⁻¹ log (Z_P / Z_A)`, `ϰ = (π²/3) ∂β/∂δ`, `w` is the logarithm of
the factor that is taken out of `Z_A`, and `H` is the deficit: `e^{-w} Z_A → e^{-𝒱 H}`.
`w`, `H` and `ϰ` are not defined here, so only the four leaves together mean something. For example `w = log ‖Z_A‖`, `H = 0` satisfies the clauses
`vacuum`, `meas` and `rare` for every family; then `growth` and `EnergySign` ask more than the notes give (`Checks/Trivial.lean`, `vacuum_trivial`). -/
structure Boxes (fam : CouplingFamily) where
  c : ℕ → ℕ
  mono : StrictMono c
  e : ℕ → ℝ → ℝ
  u : ℕ → ℝ → ℝ
  ϰ : ℕ → ℝ → ℝ
  H : ℕ → ℝ → ℝ
  w : ℝ → ℕ → ℕ → ℝ

/-- The interval of couplings. -/
abbrev _root_.LatticeGap.CouplingFamily.I (fam : CouplingFamily) : Set ℝ := Icc fam.lo fam.hi

variable {fam : CouplingFamily}

/-- **Inner node**, proved from the core leaves (`familyLeaves_of_core`). The limits at one fixed period. For almost every coupling the cutoff can be removed along `c` in the normalized `Z_A`, in
`Z_P / Z_A` and in the energy density. The first two limits are **positive**: `e^{-𝒱 H}` (this is `D_i > 0`) and `e^{-𝒱 u}` (`r_i > 0`).
So `e i δ` does not change on further cutoff subsequences. `u` is an integral of `4 ϰ e`.
Source: Vacuum energy §2 Lemma 2, §3 Lemma 3, §4 Proposition 1 (13), (14), §5 Lemma 5. That P obeys the same local estimates
as A is only argued there (§§1, 8), and the repair (7a)-(7d) of Lemma 2 had a same-family review only.
Owner: nobody. Closest merged: `originalU05RatioTraceLog851`, `originalU05RatioShiftLimit851`; they are about abstract functions and take
derivative and convergence as hypotheses. The `S n` of `choice_of_leaves` make all these limits hold at one coupling. -/
structure BoxLimits (B : Boxes fam) : Prop where
  vacuum : ∀ i, ∀ᵐ δ ∂volume.restrict fam.I,
    Tendsto (fun N => Real.exp (-B.w δ i (B.c N)) * ‖vac (massless (fam.tr δ)) i (B.c N)‖) atTop
      (𝓝 (Real.exp (-((fam.tr δ).side i ^ 4 * B.H i δ))))
  ratio : ∀ i, ∀ᵐ δ ∂volume.restrict fam.I,
    Tendsto (fun N => ratio ((fam.tr δ).size i (B.c N)) ((fam.tr δ).β i (B.c N))) atTop
      (𝓝 (Real.exp (-((fam.tr δ).side i ^ 4 * B.u i δ))))
  energy : ∀ i, ∀ᵐ δ ∂volume.restrict fam.I, Tendsto (fun N => energy (fam.tr δ) i (B.c N)) atTop (𝓝 (B.e i δ))
  integrable : ∀ i, IntegrableOn (B.e i) fam.I ∧ IntegrableOn (fun δ => B.ϰ i δ * B.e i δ) fam.I
  rate : ∃ a > 0, ∃ b, ∀ i, ∀ δ ∈ fam.I, a ≤ B.ϰ i δ ∧ B.ϰ i δ ≤ b
  slope : ∀ i, B.u i fam.hi - B.u i fam.lo = 4 * ∫ δ in fam.I, B.ϰ i δ * B.e i δ

/-- **Inner node**, proved from the core leaves (`familyLeaves_of_core`). Large deficits are rare, and the energy density grows at most like a small power of `e^H`. The constants do not depend on
the period.
Source: Vacuum energy §6, Lemma 6 (a) and (b). Owner: nobody. Closest merged: `originalU05AnalyticDeficitMoment851` for (a); it assumes the
factorization of `Z_A`. For (b) only the last step, `OriginalU05AdaptiveNormalization851`; the small cells (19)-(21) are missing. -/
structure LargeDeficits (B : Boxes fam) : Prop where
  meas : ∀ i, AEMeasurable (B.H i) (volume.restrict fam.I)
  rare : ∃ θ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, ∫⁻ δ in fam.I, ENNReal.ofReal (Real.exp (θ * B.H i δ)) ≤ C
  growth : ∀ η > 0, ∃ C, ∀ i, ∀ᵐ δ ∂volume.restrict fam.I, |B.e i δ| ≤ C * Real.exp (η * B.H i δ)

/-- **Inner node**, proved from the core leaves (`familyLeaves_of_core`). At bounded deficit the energy density is not negative in the limit of large periods, uniformly in the coupling.
Source: Vacuum energy §6, Lemma 7 (22), with OA `overlap_vacuum_energy_sign_dec25.md` Theorem 2. The proof uses limits in which the
coupling varies with the period; the note says that the older notes allow this and does not repeat them.
Owner: nobody. Closest merged: `originalU05BoundedDeficitSign_ae851`; it assumes the compactness and the sign of the limit. -/
def EnergySign (B : Boxes fam) : Prop :=
  ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ᵐ δ ∂volume.restrict fam.I, B.H i δ ≤ K → -B.e i δ ≤ ε

/-- **Inner node**, proved from the core leaves (`familyLeaves_of_core`). `𝒱⁻¹ log (Z_P / Z_A)` tends to 0 with the period, uniformly in the coupling. The lattice of `(i, N)` at one coupling is that
of `(i - k, N + K)` at another one, so the volume grows and the logarithm stays, up to the negative part of the energy.
Source: Vacuum energy §5 (15)-(18), §7 Proposition 2 (23), Corollary 2. The recursion needs the other leaves also for the shifted cutoffs
`c N + l K`, uniformly in `l`, and on a larger interval of couplings; a proof must carry these.
Owner: nobody. Closest merged: `originalU05ActualRatioRecursion851`, `originalU05EnergyUniform_tendsto851`; the identity (16) of the two
lattices is a hypothesis there. -/
def RatioVolume (B : Boxes fam) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ fam.I, |B.u i δ| ≤ ε

/-- The leaves about the family of couplings. -/
structure FamilyLeaves (B : Boxes fam) : Prop where
  limits : BoxLimits B
  deficits : LargeDeficits B
  sign : EnergySign B
  volume : RatioVolume B

/-- The negative part of the energy tends to 0 in the mean. [Vacuum energy, proof of Proposition 2] -/
theorem negative_small {B : Boxes fam} (h : FamilyLeaves B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∫ δ in fam.I, max (-B.e i δ) 0 ≤ ε := by
  obtain ⟨θ, hθ, C, hC, rare⟩ := h.deficits.rare
  obtain ⟨A, hA⟩ := h.deficits.growth (θ / 2) (by positivity)
  set A' := max A 1
  have hA' : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ℓ := fam.hi - fam.lo
  have hℓ : 0 < ℓ := sub_pos.2 fam.lt
  -- the cut in the deficit
  have lim : Tendsto (fun K : ℝ => A' * Real.exp (-(θ / 2 * K)) * C.toReal) atTop (𝓝 0) := by
    have : Tendsto (fun K : ℝ => Real.exp (-(θ / 2 * K))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < θ / 2))
    simpa using (this.const_mul A').mul_const C.toReal
  obtain ⟨K, hK⟩ := (lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
  filter_upwards [h.sign K (ε / (2 * ℓ)) (by positivity)] with i hs
  have mE : AEMeasurable (fun δ => Real.exp (θ * B.H i δ)) (volume.restrict fam.I) :=
    Real.measurable_exp.comp_aemeasurable ((h.deficits.meas i).const_mul θ)
  have fin : ∫⁻ δ in fam.I, ENNReal.ofReal (Real.exp (θ * B.H i δ)) < ∞ := (rare i).trans_lt hC.lt_top
  have iE : Integrable (fun δ => Real.exp (θ * B.H i δ)) (volume.restrict fam.I) :=
    ⟨mE.aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]⟩
  have bE : ∫ δ in fam.I, Real.exp (θ * B.H i δ) ≤ C.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) iE.1]
    exact ENNReal.toReal_mono hC (rare i)
  have pt : ∀ᵐ δ ∂volume.restrict fam.I,
      max (-B.e i δ) 0 ≤ ε / (2 * ℓ) + A' * Real.exp (-(θ / 2 * K)) * Real.exp (θ * B.H i δ) := by
    filter_upwards [hs, hA i] with δ h1 h2
    have pos : 0 < A' * Real.exp (-(θ / 2 * K)) * Real.exp (θ * B.H i δ) := by positivity
    have pos' : 0 < ε / (2 * ℓ) := by positivity
    refine max_le ?_ (by linarith)
    rcases le_or_lt (B.H i δ) K with hk | hk
    · linarith [h1 hk]
    · have e1 : Real.exp (θ / 2 * B.H i δ) ≤ Real.exp (-(θ / 2 * K)) * Real.exp (θ * B.H i δ) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
      calc -B.e i δ ≤ A * Real.exp (θ / 2 * B.H i δ) := (neg_le_abs _).trans h2
        _ ≤ A' * (Real.exp (-(θ / 2 * K)) * Real.exp (θ * B.H i δ)) :=
          mul_le_mul (le_max_left _ _) e1 (Real.exp_pos _).le hA'.le
        _ ≤ _ := by rw [← mul_assoc]; linarith
  have i1 : Integrable (fun _ : ℝ => ε / (2 * ℓ)) (volume.restrict fam.I) :=
    integrableOn_const.2 (Or.inr (by simp [Real.volume_Icc]))
  have ineg : Integrable (fun δ => max (-B.e i δ) 0) (volume.restrict fam.I) :=
    (h.limits.integrable i).1.neg.sup (integrable_zero _ _ _)
  calc ∫ δ in fam.I, max (-B.e i δ) 0
      ≤ ∫ δ in fam.I, (ε / (2 * ℓ) + A' * Real.exp (-(θ / 2 * K)) * Real.exp (θ * B.H i δ)) :=
        integral_mono_ae ineg (i1.add (iE.const_mul _)) pt
    _ = ε / 2 + A' * Real.exp (-(θ / 2 * K)) * ∫ δ in fam.I, Real.exp (θ * B.H i δ) := by
        rw [integral_add i1 (iE.const_mul _), integral_const_mul]
        congr 1
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, Real.volume_real_Icc_of_le fam.lt.le,
          smul_eq_mul]
        change ℓ * (ε / (2 * ℓ)) = ε / 2
        field_simp
        ring
    _ ≤ ε / 2 + A' * Real.exp (-(θ / 2 * K)) * C.toReal := by gcongr
    _ ≤ ε := by linarith

/-- The energy density tends to 0 in the mean over the couplings. [Vacuum energy (23), (24)] -/
theorem mean_energy {B : Boxes fam} (h : FamilyLeaves B) :
    Tendsto (fun i => ∫⁻ δ in fam.I, ‖B.e i δ‖ₑ) atTop (𝓝 0) := by
  obtain ⟨a, ha, b, rate⟩ := h.limits.rate
  have hb : 0 < b := ha.trans_le ((rate 0 fam.lo ⟨le_rfl, fam.lt.le⟩).1.trans (rate 0 fam.lo ⟨le_rfl, fam.lt.le⟩).2)
  have real : Tendsto (fun i => ∫ δ in fam.I, ‖B.e i δ‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [negative_small h (show 0 < a * ε / (8 * b) by positivity),
      h.volume (a * ε / 2) (by positivity)] with i hn hu
    have ie := (h.limits.integrable i).1
    have ineg : Integrable (fun δ => max (-B.e i δ) 0) (volume.restrict fam.I) := ie.neg.sup (integrable_zero _ _ _)
    have key : a * ∫ δ in fam.I, ‖B.e i δ‖ ≤
        (∫ δ in fam.I, B.ϰ i δ * B.e i δ) + 2 * b * ∫ δ in fam.I, max (-B.e i δ) 0 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h.limits.integrable i).2 (ineg.const_mul _)]
      refine setIntegral_mono_on (ie.norm.const_mul a) ((h.limits.integrable i).2.add (ineg.const_mul _)) measurableSet_Icc
        fun δ hδ => ?_
      obtain ⟨r1, r2⟩ := rate i δ hδ
      simp only [Real.norm_eq_abs]
      rcases le_total 0 (B.e i δ) with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_right (by linarith)]; nlinarith
      · rw [abs_of_nonpos h0, max_eq_left (by linarith)]; nlinarith
    have s := h.limits.slope i
    have h1 := abs_le.1 (hu fam.hi ⟨fam.lt.le, le_rfl⟩)
    have h2 := abs_le.1 (hu fam.lo ⟨le_rfl, fam.lt.le⟩)
    have h3 : 2 * b * ∫ δ in fam.I, max (-B.e i δ) 0 ≤ a * ε / 4 := by
      calc _ ≤ 2 * b * (a * ε / (8 * b)) := by gcongr
        _ = _ := by field_simp; ring
    have nn : 0 ≤ ∫ δ in fam.I, ‖B.e i δ‖ := integral_nonneg fun _ => norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg nn]
    have : a * ∫ δ in fam.I, ‖B.e i δ‖ < a * ε := by nlinarith [mul_pos ha hε]
    exact lt_of_mul_lt_mul_left this ha.le
  have e : ∀ i, ∫⁻ δ in fam.I, ‖B.e i δ‖ₑ = ENNReal.ofReal (∫ δ in fam.I, ‖B.e i δ‖) := fun i =>
    (ofReal_integral_norm_eq_lintegral_enorm (h.limits.integrable i).1).symm
  simp only [e]
  simpa using ENNReal.tendsto_ofReal real

/-- **One coupling and one trajectory.** The trajectory has the couplings of `δ` at **all** periods, the cutoffs `B.c` that were fixed
before `δ`, and the thinned periods `p`. It has zero energy (`Choice`) and the lower bound of the vacuum of `Bounds.lean` with the scalar
`B.w`. `S n` are any countably many further conditions that hold for almost every `δ`; the other parts of the DAG put theirs here. -/
theorem choice_of_leaves {B : Boxes fam} (h : FamilyLeaves B) {S : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂volume.restrict fam.I, S n δ) :
    ∃ δ ∈ fam.I, (∀ n, S n δ) ∧ ∃ (p : ℕ → ℕ) (hp : StrictMono p),
      Choice ((fam.tr δ).sub p B.c hp B.mono) ∧
      VacuumLower (tr := (fam.tr δ).sub p B.c hp B.mono) fun i N => B.w δ (p i) (B.c N) := by
  obtain ⟨θ, hθ, C, hC, rare⟩ := h.deficits.rare
  have vol : volume fam.I ≠ 0 := by simp [Real.volume_Icc, fam.lt]
  obtain ⟨δ, hδ, hS, p, hp, he, K, hK⟩ := one_coupling vol (fun i => (h.limits.integrable i).1.aestronglyMeasurable)
    h.deficits.meas (mean_energy h) hθ hC rare
    (S := fun n δ => S n δ ∧
      Tendsto (fun N => Real.exp (-B.w δ n (B.c N)) * ‖vac (massless (fam.tr δ)) n (B.c N)‖) atTop
        (𝓝 (Real.exp (-((fam.tr δ).side n ^ 4 * B.H n δ)))) ∧
      Tendsto (fun N => Energy.ratio ((fam.tr δ).size n (B.c N)) ((fam.tr δ).β n (B.c N))) atTop
        (𝓝 (Real.exp (-((fam.tr δ).side n ^ 4 * B.u n δ)))) ∧
      Tendsto (fun N => Energy.energy (fam.tr δ) n (B.c N)) atTop (𝓝 (B.e n δ)))
    (fun n => (cond n).and ((h.limits.vacuum n).and ((h.limits.ratio n).and (h.limits.energy n)))) measurableSet_Icc
  refine ⟨δ, hδ, fun n => (hS n).1, p, hp, ⟨Eventually.of_forall fun i => ⟨_, Real.exp_pos _, (hS (p i)).2.2.1⟩,
    fun i => B.e (p i) δ, Eventually.of_forall fun i => (hS (p i)).2.2.2, he⟩, K + 1, Eventually.of_forall fun i => ?_⟩
  have side : 0 < (fam.tr δ).side (p i) := by
    rw [← (fam.tr δ).lattice_side (p i) 0]
    have := ((fam.tr δ).lattice (p i) 0).lower
    have := (fam.tr δ).a_pos 0
    positivity
  have lt : Real.exp (-((fam.tr δ).side (p i) ^ 4 * (K + 1))) < Real.exp (-((fam.tr δ).side (p i) ^ 4 * B.H (p i) δ)) := by
    apply Real.exp_lt_exp.2
    have : (0 : ℝ) < (fam.tr δ).side (p i) ^ 4 := by positivity
    nlinarith [hK i]
  filter_upwards [(hS (p i)).2.1.eventually (lt_mem_nhds lt)] with N hN
  change Real.exp (B.w δ (p i) (B.c N) - (K + 1) * (fam.tr δ).side (p i) ^ 4) ≤ ‖vac (massless (fam.tr δ)) (p i) (B.c N)‖
  have e1 : Real.exp (B.w δ (p i) (B.c N) - (K + 1) * (fam.tr δ).side (p i) ^ 4) =
      Real.exp (B.w δ (p i) (B.c N)) * Real.exp (-((fam.tr δ).side (p i) ^ 4 * (K + 1))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1]
  calc _ ≤ Real.exp (B.w δ (p i) (B.c N)) *
        (Real.exp (-B.w δ (p i) (B.c N)) * ‖vac (massless (fam.tr δ)) (p i) (B.c N)‖) :=
        mul_le_mul_of_nonneg_left hN.le (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-! ## `Grid` on the thinned trajectory -/

/-- The data of the notes on the thinned trajectory. -/
def notesSub {tr : Trajectory} (D : Notes tr) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) : Notes (tr.sub p c hp hc) where
  R := D.R.sub p c hp hc
  z i N := D.z (p i) (c N)
  G := D.G
  θ := D.θ
  a₀ := D.a₀

/-- `Grid` does not restrict which periods and cutoffs are kept. -/
theorem grid_sub {tr : Trajectory} {D : Notes tr} (h : Grid D) {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    Grid (notesSub D p c hp hc) where
  pos := h.pos
  sites := hc.tendsto_atTop.eventually h.sites
  cells x := by
    obtain ⟨m, h1, h2⟩ := h.cells x
    exact ⟨m, h1, hp.tendsto_atTop.eventually h2⟩

/-! ## From the lattice number to `EnergyZero` -/

/-- `h` is 1 near the support of `g`. -/
def Plateau (h g : Test) : Prop :=
  HasCompactSupport h ∧ ∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, h x = 1

variable (P : Programme)

/-- **Inner node**, proved (`boxFlux_of_formula`). At a large fixed period the Euclidean flux of `J̄` around `J` is a bounded number `κ_i` times the energy density times
`t^μ ∫ g`, up to an error that vanishes with the period. In the notes `κ_i` is, up to a sign, the constant `a` of the algebra and the error is
zero; the error leaves room for the residual mass and for labels that agree with the currents only in the limit of large periods.
The statement is about the lattices, the fields `P.R` and the lattice names `n.J`, `n.Jb` of the currents. It does not mention the limit theory, so it
can be proved before the reconstruction.
With `Choice P.tr`, as in `final_of_leaves`, the energy tends to 0 and `κ` is bounded, so the leaf is equivalent to: **the lattice flux of `J̄` around `J`
tends to 0** (`Checks/Trivial.lean`, `boxFlux_iff`). The number `κ_i` is the route of the notes, not extra content.
The energy is that of mass 0 at the couplings of `P.tr`; the words have the mass of `P.tr` (`BoundsSplit.MassComparison` joins them).
The notes need at each large period that the limits of `Z_P / Z_A` and of the normalized `Z_A` are positive (`r_i > 0`, `D_i > 0`). The first is a premise
here. The second is not in `Choice`, because the scalar that normalizes `Z_A` has no definition in Lean. A bounded `κ` needs more: deficits that stay
bounded along the periods (Vacuum energy (19), (21) bound `a_i` only then). `choice_of_leaves` gives both, as `VacuumLower` with `B.w`, and
`final_of_family` hands it to the leaves about the programme. So prove this leaf there, not for an arbitrary trajectory with `Choice`.
The notes have the formula with labels that depend on the period and converge; the step to one pair of labels is not written.
Source: Vacuum energy §4 Lemma 4 (9)-(12), Proposition 1 (13), (14); OA `overlap_trace_action_dec26.md` Theorem 1 (30);
OA `overlap_supercharge_algebra_dec25.md` (23), (23b); to the fields of `P.R`: OA `overlap_schedule_older_fields_dec26.md` Theorem 2,
OA `overlap_schedule_symmetry_dec26.md` §6. That one pair of labels serves all periods is in none of them in this form.
Owner: nobody. Closest merged: `originalU05CurrentFluxTrace851`; matrix algebra, with the flux and the trace as hypotheses. -/
def BoxFlux (n : Names) : Prop :=
  ∃ (κ : ℕ → ℂ) (C : ℝ), (∀ i, ‖κ i‖ ≤ C) ∧
    ∀ (μ : Fin 4) (α α' : Fin 2) (h g : Test), HasCompactSupport g → Plateau h g → ∀ ε > 0, ∀ᶠ i in atTop, ∀ (r e : ℝ), 0 < r →
      Tendsto (fun N => ratio (P.tr.size i N) (P.tr.β i N)) atTop (𝓝 r) → Tendsto (energy P.tr i) atTop (𝓝 e) →
      ∀ᶠ N in atTop,
        ‖∑ ν, P.R.corr i N ![n.Jb ν α', n.J μ α] ![partialT ν h, g] - κ i * e * tm μ α α' * ∫ x, g x‖ ≤ ε

/-- The currents are odd and `J̄` is conserved. -/
def OddConserved (T : Theory) : Prop :=
  (∀ μ α, T.par (T.J μ α) = -T.J μ α ∧ T.par (T.Jb μ α) = -T.Jb μ α) ∧ ∀ α, ∑ μ, T.der μ (T.Jb μ α) = 0

/-- **Inner node**, proved (`oddCurrents_of_conserved`). The supercurrents are fermions and `J̄` is conserved, without the premise `EnergyZero`. `Charges.conserved_of_leaves` has this
premise and must not be used here.
Source: OA `overlap_schedule_symmetry_dec26.md` Lemma 1 (a), by OA "Both deletions" (7); neither assumes zero energy.
Owner: nobody. Closest merged: `overlap_current_conservation_20261230` (#1737), from the charges and with zero energy. -/
def OddCurrents : Prop := ∀ s, OddConserved (P.limit s).T

/-- **Leaf. Closed: no lattice.** The vacuum value of the anticommutator of the charge of `J̄` with `J` at real time is the
Euclidean flux of `J̄` around `J`. Both sides are a constant times `∫ g`. The sign is `+` because time grows from left to right in `euclid`.
Clauses of the reconstruction that are used: `value` and `continues` (the two-point function at Euclidean and at real points), `der`,
`locality` (the edge of `f` does not matter, as `2ρ + τ < r`), translations, and the exchange of odd labels in `PointClauses`.
Source: OA `overlap_locality_dec26.md` Theorem 2 (5) with (6) of its proof, at the vacuum and with `O = J`; in this geometry OA
`overlap_schedule_operators_dec26.md` Theorem 4 (b) (9). Both notes assume zero energy; here the clauses in `Axioms` and `Built` that they get from it are
premises. The step (6) does not use the value of the energy, and the leaf must not get the premise `e = 0`. Owner: upstream, claimed on #1686 on 2026-12-30. Closest merged: `actualRNGraphLaw_local`. -/
def FluxAtRealTime : Prop :=
  ∀ S G o M, Axioms S G o → Built S G o M → OddConserved M.T →
    ∀ (V Vb : Fin 4 → Fin 2 → Label), (∀ μ α, M.read (V μ α) = M.T.J μ α ∧ M.read (Vb μ α) = M.T.Jb μ α) →
    ∀ (α' : Fin 2) (μ : Fin 4) (α : Fin 2) (g f h : Test) (ρ τ r : ℝ), InDiamond ρ g → 2 * ρ + τ < r → ChargeProfile τ r f →
      Plateau h g →
      ⟪(M.T.Ω : M.T.H), ((M.T.field (M.T.Jb 0 α') f * M.T.field (M.T.J μ α) g +
        M.T.field (M.T.J μ α) g * M.T.field (M.T.Jb 0 α') f) M.T.Ω : M.T.H)⟫_ℂ =
      ∑ ν, ∫ x : Fin 2 → E4, G 2 x ![Vb ν α', V μ α] * ∏ j, (![partialT ν h, g] : Fin 2 → Test) j (x j)

/-- The support of a test function in a diamond is compact. -/
theorem compact_of_diamond {ρ : ℝ} {g : Test} (hg : InDiamond ρ g) : HasCompactSupport g := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
    ((Metric.isBounded_closedBall (x := (0 : E4)) (r := 2 * |ρ|)).subset fun x hx => ?_)
  have h := hg x hx
  have h0 := Real.sqrt_nonneg (spaceSq x)
  have hs : 0 ≤ spaceSq x := by unfold spaceSq; positivity
  have hρ : 0 < ρ := lt_of_le_of_lt (by positivity) h
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, abs_of_pos hρ]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e : ∑ i, ‖x i‖ ^ 2 = |x 0| ^ 2 + √(spaceSq x) ^ 2 := by
    rw [Real.sq_sqrt hs, Fin.sum_univ_succ]
    simp [spaceSq, Real.norm_eq_abs, sq_abs]
  rw [e]
  nlinarith [abs_nonneg (x 0)]

theorem exists_plateau {g : Test} (hg : HasCompactSupport g) : ∃ h, Plateau h g := by
  obtain ⟨O, hO, hgO, hc⟩ := exists_isOpen_superset_and_isCompact_closure hg.isCompact
  obtain ⟨χ, cs, -, one, -⟩ := VectorMeasure.exists_bump hc isOpen_univ (subset_univ _)
  refine ⟨SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ, cs.comp_left (g := Complex.ofRealCLM) (by simp), O, hO, hgO, fun x hx => ?_⟩
  simp [one x (subset_closure hx)]

/-- The derivatives of a plateau are away from `g`. -/
theorem separated {h g : Test} (hg : HasCompactSupport g) (hp : Plateau h g) (ν : Fin 4) : Sp ![partialT ν h, g] := by
  obtain ⟨hc, O, hO, hgO, one⟩ := hp
  have sub : tsupport (partialT ν h) ⊆ tsupport h := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
    by_contra hn
    refine hx ?_
    have z : (h : E4 → ℂ) =ᶠ[𝓝 x] fun _ => 0 := not_mem_tsupport_iff_eventuallyEq.1 hn
    simp [partialT, SchwartzMap.pderivCLM_apply, z.fderiv_eq]
  have off : tsupport (partialT ν h) ⊆ Oᶜ := by
    refine closure_minimal (fun x hx hxO => hx ?_) hO.isClosed_compl
    have z : (h : E4 → ℂ) =ᶠ[𝓝 x] fun _ => 1 := eventually_of_mem (hO.mem_nhds hxO) one
    simp [partialT, SchwartzMap.pderivCLM_apply, z.fderiv_eq]
  have dis : Disjoint (tsupport (partialT ν h)) (tsupport g) :=
    disjoint_of_subset off hgO disjoint_compl_left
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · fin_cases j
    · exact hc.of_isClosed_subset (isClosed_tsupport _) sub
    · exact hg
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact dis
    · exact dis.symm
    · exact absurd rfl hij

variable {P}

/-- **Node `VacuumEnergyZero`.** `Choice P.tr` is the choice of couplings and periods. The other hypotheses are leaves; `SeparatedWords`
and the leaves in `Built` are the ones that `Root.lean` has already. `named` ties the currents of the limit theory to the lattice fields in `BoxFlux`. -/
theorem vacuumEnergyZero_of_leaves {E : Euclid P} {n : Names} (choice : Choice P.tr) (named : Named P n) (box : BoxFlux P n) (odd : OddCurrents P)
    (real : FluxAtRealTime) (words : SeparatedWords P E) (fields : LatticeFacts P E) (closed : ClosedLeaves)
    (chosen : Chosen P E) : P.VacuumEnergyZero := by
  intro s α' μ α g f ρ τ r hg hr hf
  obtain ⟨κ, C, hκ, flux⟩ := box
  set V := n.J with hV
  set Vb := n.Jb with hVb
  have reads (μ α) : (P.limit s).read (V μ α) = (P.limit s).T.J μ α ∧ (P.limit s).read (Vb μ α) = (P.limit s).T.Jb μ α :=
    ⟨(named s).J μ α, (named s).Jb μ α⟩
  have cg := compact_of_diamond hg
  obtain ⟨h, hh⟩ := exists_plateau cg
  have ax : Axioms s.S (E.G s) (E.o s) :=
    ⟨fields.points s, fields.trans s, fields.rot s, fields.der s, fields.refl s, fields.bound s⟩
  rw [real _ _ _ _ ax (built fields closed chosen s) (odd s) V Vb reads α' μ α g f h ρ τ r hg hr hf hh]
  -- the flux goes to zero, by the choice of the trajectory
  obtain ⟨e, he, he0⟩ := choice.energy
  have z : Tendsto (fun i => κ (s.p i) * (e (s.p i) : ℂ) * tm μ α α' * ∫ x, g x) atTop (𝓝 0) := by
    have h0 : Tendsto (fun i => (e (s.p i) : ℂ)) atTop (𝓝 0) := by
      exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp (he0.comp s.hp.tendsto_atTop)
    have h1 : Tendsto (fun i => κ (s.p i) * (e (s.p i) : ℂ)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun i => C * ‖(e (s.p i) : ℂ)‖) atTop (𝓝 0) := by simpa using h0.norm.const_mul C
      exact squeeze_zero_norm (fun i => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hκ _) (norm_nonneg _))) h2
    simpa using (h1.mul_const (tm μ α α')).mul_const (∫ x, g x)
  -- and it converges to the point functions
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨i, h1, h2, ⟨r, h3, h4⟩, h5, h6⟩ := ((s.hp.tendsto_atTop.eventually (flux μ α α' h g cg hh (ε / 4) (by positivity))).and
    ((s.hp.tendsto_atTop.eventually he).and ((s.hp.tendsto_atTop.eventually choice.ratio).and
      ((eventually_all.2 fun ν => words s 2 ![Vb ν α', V μ α] ![partialT ν h, g] (separated cg hh ν) (ε / 16) (by positivity)).and
        ((Metric.tendsto_nhds.1 z) (ε / 4) (by positivity)))))).exists
  obtain ⟨N, h7, h8⟩ := ((s.hc.tendsto_atTop.eventually (h1 r _ h3 h4 h2)).and
    (eventually_all.2 h5)).exists
  rw [dist_zero_right] at h6
  have h9 : ‖∑ ν, (P.R.corr (s.p i) (s.c N) ![Vb ν α', V μ α] ![partialT ν h, g] -
      ∫ x : Fin 2 → E4, E.G s 2 x ![Vb ν α', V μ α] * ∏ j, (![partialT ν h, g] : Fin 2 → Test) j (x j))‖ ≤ ε / 4 :=
    (norm_sum_le_of_le _ fun ν _ => (h8 ν).le).trans (by simp; linarith)
  rw [Finset.sum_sub_distrib] at h9
  generalize ∑ ν, P.R.corr (s.p i) (s.c N) ![Vb ν α', V μ α] ![partialT ν h, g] = a at h7 h9
  generalize κ (s.p i) * (e (s.p i) : ℂ) * tm μ α α' * ∫ x, g x = b at h6 h7
  have t1 := norm_sub_norm_le a b
  have t2 := norm_le_norm_add_norm_sub a
    (∑ ν, ∫ x : Fin 2 → E4, E.G s 2 x ![Vb ν α', V μ α] * ∏ j, (![partialT ν h, g] : Fin 2 → Test) j (x j))
  linarith

end LatticeDag.Energy

#print axioms LatticeDag.Energy.choice_of_leaves
#print axioms LatticeDag.Energy.grid_sub
#print axioms LatticeDag.Energy.vacuumEnergyZero_of_leaves
