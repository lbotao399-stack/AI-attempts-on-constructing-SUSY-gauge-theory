import Recon.Proof.PairBoundary
import Recon.Proof.PointPairing
import Recon.Proof.HeatCalculus

/-! # Limits of the regulated products

`A k V z` are the vectors at complex points. The two orders of the two fields are regulated by heat operators, such that the field `Q` is at the same complex
time `y⁰ + 2iε` in both orders. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes Recon

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace WardReal

variable {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

/-- Convergence in all energy norms. -/
def EnLim (T : Theory) (x : ℝ → T.U.smooth) (y : T.U.smooth) : Prop :=
  ∀ k, Tendsto (fun ε => (T.U.energy k (x ε) : T.H)) (𝓝[>] 0) (𝓝 (T.U.energy k y : T.H))

theorem EnLim.zero {x : ℝ → T.U.smooth} {y : T.U.smooth} (h : EnLim T x y) : Tendsto (fun ε => (x ε : T.H)) (𝓝[>] 0) (𝓝 (y : T.H)) := by
  have := h 0
  simpa [PoincareRep.energy] using this

theorem EnLim.const (y : T.U.smooth) : EnLim T (fun _ => y) y := fun _ => tendsto_const_nhds

/-- A heat operator does not change the limit. -/
theorem EnLim.act (hT : Core T) (hκ : IsHeat κ) {c : ℝ} (hc : 0 < c) {x : ℝ → T.U.smooth} {y : T.U.smooth} (h : EnLim T x y) :
    EnLim T (fun ε => Energy.act T.U (κ (c * ε)) (x ε)) y := by
  obtain ⟨β, hβ, e⟩ := hκ
  obtain ⟨b, lim⟩ := damping T.H T.U hT.spectrum β κ hβ e
  have sc : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => c * ε) (𝓝 0) (𝓝 (c * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using mul_pos hc hε
  intro k
  simp only [Energy.energy_act]
  have d := tendsto_iff_norm_sub_tendsto_zero.mp (h k)
  have r : Tendsto (fun ε => Band.smear T.U (κ (c * ε)) ((T.U.energy k (x ε) : T.H) - T.U.energy k y)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with ε hε using b _ (mul_pos hc hε) _) d
  have := r.add ((lim (T.U.energy k y)).comp sc)
  simpa using this

theorem EnLim.field (hT : Core T) (V : T.L) (h : Test) {x : ℝ → T.U.smooth} {y : T.U.smooth} (hx : EnLim T x y) :
    EnLim T (fun ε => T.field V h (x ε)) (T.field V h y) := fun k => field_lim_vector hT.laws V h hx k

theorem up_mem {m : ℕ} {z' : Fin m → Fin 4 → ℂ} (hz' : z' ∈ tubeP m) {σ : ℝ} (hσ : 0 ≤ σ) : upAll σ z' ∈ tubeP m :=
  shift_mem hz' (t := (σ : ℂ) * I) (by simpa using hσ)

section points
variable (hT : Core T) (hκ : IsHeat κ) (hA : PointField T κ A) {m : ℕ} (V' : Fin m → T.L) {z' : Fin m → Fin 4 → ℂ} (hz' : z' ∈ tubeP m)
include hT hκ hA hz'

theorem heat_vector {σ : ℝ} (hσ : 0 < σ) : A m V' (upAll σ z') = Energy.act T.U (κ σ) (A m V' z') :=
  Subtype.ext (Recon.Pairing.heatPoints hT hκ hA V' hz' hσ).symm

theorem point_lim : EnLim T (fun ε => A m V' (upAll ε z')) (A m V' z') := by
  intro k
  refine ((EnLim.act hT hκ one_pos (EnLim.const (A m V' z'))) k).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [heat_vector hT hκ hA V' hz' hε, one_mul]

/-- The first order: `P` before `Q`. -/
theorem lim_before (P Q : T.L) {f h : Test} (cf : HasCompactSupport f) (ch : HasCompactSupport h) (u : T.H) :
    Tendsto (fun ε => ∫ x : E4, ∫ y : E4, f x * h y * ⟪u, (A (m + 1 + 1) (Fin.cons P (Fin.cons Q V')) (PairB.two ε (upAll ε z') x y) : T.H)⟫_ℂ) (𝓝[>] 0)
      (𝓝 ⟪u, (T.field P f (T.field Q h (A m V' z')) : T.H)⟫_ℂ) := by
  have l := (((point_lim hT hκ hA V' hz').field hT Q h).act hT hκ one_pos).field hT P f |>.act hT hκ one_pos
  refine ((tendsto_const_nhds (x := u)).inner l.zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  rw [PairB.two_step hT.laws hA V' P Q (up_mem hz' hε.le) cf ch hε, one_mul]
  rfl

/-- The second order: `Q` before `P`. -/
theorem lim_after (P Q : T.L) {f h : Test} (cf : HasCompactSupport f) (ch : HasCompactSupport h) (u : T.H) :
    Tendsto (fun ε => ∫ y : E4, ∫ x : E4, h y * f x * ⟪u, (A (m + 1 + 1) (Fin.cons Q (Fin.cons P V')) (upAll ε (PairB.two ε z' y x)) : T.H)⟫_ℂ) (𝓝[>] 0)
      (𝓝 ⟪u, (T.field Q h (T.field P f (A m V' z')) : T.H)⟫_ℂ) := by
  have l := ((((EnLim.const (A m V' z')).field hT P f).act hT hκ one_pos).field hT Q h |>.act hT hκ one_pos).act hT hκ one_pos
  refine ((tendsto_const_nhds (x := u)).inner l.zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have sy := (heatCalculus T.H T.U hT.spectrum κ hκ).symm ε hε
  have st := PairB.two_step hT.laws hA V' Q P hz' ch cf hε (Band.smear T.U (κ ε) u)
  rw [sy] at st
  simp only [one_mul]
  refine st.symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only
  rw [sy, Recon.Pairing.heatPoints hT hκ hA _ (PairB.two_mem hε hz' y x) hε]

/-- One field. -/
theorem lim_one (Q : T.L) {h : Test} (ch : HasCompactSupport h) (u : T.H) :
    Tendsto (fun ε => ∫ y : E4, h y * ⟪u, (A (m + 1) (Fin.cons Q V') (Fin.cons (up (2 * ε) y) (upAll (2 * ε) (upAll ε z'))) : T.H)⟫_ℂ) (𝓝[>] 0)
      (𝓝 ⟪u, (T.field Q h (A m V' z') : T.H)⟫_ℂ) := by
  have l := ((point_lim hT hκ hA V' hz').field hT Q h).act hT hκ two_pos
  refine ((tendsto_const_nhds (x := u)).inner l.zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  exact (hA.step m (Fin.cons Q V') h ch (2 * ε) (by linarith) _ (up_mem hz' hε.le) u).symm

end points

end WardReal
