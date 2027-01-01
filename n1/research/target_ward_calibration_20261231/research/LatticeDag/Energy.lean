import LatticeGap.Limit
import LatticeGap.Xi.Ensemble

noncomputable section
open scoped Topology SchwartzMap InnerProductSpace ENNReal
open MeasureTheory Filter Set GoT GoT.Theory LatticeGap XuGap.ActualFiniteSU2OverlapU01

namespace LatticeDag.Energy

/-- Verbatim from `LatticeDag.Bounds` line 687. -/
def vac (tr : Trajectory) (i N : ℕ) : ℂ := denominator (n := tr.size i N) (tr.β i N) (tr.m i N)

/-- Verbatim from `LatticeDag.Bounds` line 690. -/
def massless (tr : Trajectory) : Trajectory :=
  { tr with m := fun _ _ => 0, m_nonneg := fun _ _ => le_rfl, m_lim := fun i K => by simp }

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

end LatticeDag.Energy
