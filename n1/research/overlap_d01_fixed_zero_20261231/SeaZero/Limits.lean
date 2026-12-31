import SeaZero.Modulus

/-! On a fixed bare grid the massless signed reading has a uniform linear approximation. The bound is before any choice of tests. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
variable {r : FixedRegulator} {f w : Family (bare r)} {q : Spectator (bare r)} {A B M : ℝ}
  (hf : Controlled (stage r 0) f A) (hw : Controlled (stage r 0) w B)
  (hq : Measurable q) (bq : ∀ x, ‖q x‖ ≤ M)

theorem volume_eventually (r : FixedRegulator) :
    ∀ᶠ m in 𝓝 (0 : ℝ), volume r m ≠ 0 :=
  (volume_continuous r).continuousAt.eventually_ne (volume_pos r).ne'

include hf hw

theorem uniform_linear (M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m in 𝓝 (0 : ℝ),
      ∀ t : Spectator (bare r), Measurable t → (∀ x, ‖t x‖ ≤ M) →
        ‖score r f w t m - value (bare r) f w t‖ ≤ |m| * K := by
  let K := |modulus r f w M 0| + 1
  have above : modulus r f w M 0 < K := lt_of_le_of_lt (le_abs_self _)
    (lt_add_one _)
  refine ⟨K, by unfold K; positivity, ?_⟩
  have h := (modulus_cont (r:=r) (f:=f) (w:=w) (M:=M)).tendsto.eventually
    (gt_mem_nhds above)
  filter_upwards [h,volume_eventually r] with m hm hv t ht bt
  exact (uniform_test hf hw ht bt hv).trans
    (mul_le_mul_of_nonneg_left (le_of_lt hm) (abs_nonneg _))

theorem adaptive_limit {α : Type*} {l : Filter α} {m : α → ℝ}
    (hm : Tendsto m l (𝓝 0)) (t : α → Spectator (bare r))
    (ht : ∀ j, Measurable (t j)) (bt : ∀ j x, ‖t j x‖ ≤ M) :
    Tendsto (fun j => score r f w (t j) (m j) - value (bare r) f w (t j)) l (𝓝 0) := by
  obtain ⟨K, _, hk⟩ := uniform_linear hf hw M
  have lim : Tendsto (fun j => |m j| * K) l (𝓝 0) := by
    simpa using hm.abs.mul_const K
  apply squeeze_zero_norm' _ lim
  filter_upwards [hm.eventually hk] with j hj
  exact hj (t j) (ht j) (bt j)

include hq bq

theorem value_limit :
    Tendsto (fun j => value (stage r j) f w q) atTop (𝓝 (value (bare r) f w q)) := by
  have h := adaptive_limit hf hw grid_limit (fun _ => q) (fun _ => hq) (fun _ => bq)
  have e : (fun j => score r f w q (grid j) - value (bare r) f w q) =
      fun j => value (stage r j) f w q - value (bare r) f w q :=
    funext fun j => by rw [score_stage]
  rw [e] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using h.norm)

#print axioms XuGap.SeaZero.volume_eventually
#print axioms XuGap.SeaZero.uniform_linear
#print axioms XuGap.SeaZero.adaptive_limit
#print axioms XuGap.SeaZero.value_limit

end XuGap.SeaZero
