import LocalBounds.BoostAxes

/-!
An arbitrary physical axis is aligned only in the spectral window of
the raw vector. The two input columns are rotated by the inverse
rotation, and their locality is uniform in both rotations.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)


theorem Compose.axis_average (B : Boosts S) (A : Rotations S SU2)
    (action : ∀ x, m.U x = S.U (-x)) (u : SU2) (D₀ : Point s)
    (b : ContDiffBump (0:ℝ)) {d : ℝ} (hd : 0 < d) {K : Set Four}
    (hK : MeasurableSet K) (sub : ∀ p ∈ K, p.1 ≤ d) :
    timeAverage b (B.flow hd.le).U (S.proj K (A.V u (D₀.block d s.Ω))) =
      S.proj K (A.V u (localColumn g pos D₀ b)) := by
  have hm : Measurable (turn (A.R u)) :=
    (continuous_fst.prodMk ((A.R u).continuous.comp continuous_snd)).measurable
  rw [A.projection _ _ hK,A.projection _ _ hK,rotation_average B hd.le,
    point_window_flow g pos B action hd D₀ b (hm hK) (fun p hp => sub (turn (A.R u) p) hp)]
  rfl

include g in
theorem Compose.axis_column (B : Boosts S) (A : Rotations S SU2)
    (action : ∀ x, m.U x = S.U (-x)) (u : SU2) {e : ℝ} (he : 0 < e)
    {k : Momentum → ℂ} (hk : Integrable k) (c : ℂ) (v : H) :
    physicalProj m Spectral.timelike (columnTest m k
      (c • s.P e (B.V (A.R u Timelike.north) (1/e) v))) =
    c • ∫ x, k x • axisOrbit B A u e x (S.proj (timelikeRegion 1 e) (A.V u⁻¹ v)) := by
  unfold columnTest
  rw [← (physicalProj m Spectral.timelike).integral_comp_comm (column_integrable m hk _),
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  have comm (a : Spacetime) (w : H) : m.U a (s.P e w) = s.P e (m.U a w) :=
    DFunLike.congr_fun (ambient_reduce m he.le a).symm.eq w
  rw [map_smul (m.U _),smul_comm (k x) c,map_smul,map_smul,comm]
  exact congrArg (fun w => c • k x • w) (axis_projection g B A action u he v x)

def Compose.axisVector (B : Boosts S) (n : Spatial) (D₀ : Point s) (j e : ℝ) : H :=
  packetWeight j e • s.P e (B.V n (1/e) (D₀.block 2 s.Ω))

def Compose.axisPacket (B : Boosts S) (A : Rotations S SU2)
    (action : ∀ x, m.U x = S.U (-x)) (u : SU2)
    (D₀ : Point s) {adj : H} {r : ℝ} (h : shellLocal A (localColumn g pos D₀ b) adj r)
    (hs : 4*(2*1)*b.rOut ≤ 1) (j K : ℝ) (k : ℝ → Momentum → ℂ)
    (hk : ∀ᶠ e in lo, Integrable (k e) ∧ (∫ x, ‖k e x‖) ≤ K) :
    Timelike.OddPatch SU2 H j (fun e => physicalProj m Spectral.timelike
      (columnTest m (k e) (axisVector B (A.R u Timelike.north) D₀ j e))) where
  field := localizedSmear (axis_local A u h)
  L := 1
  pos := one_pos
  raw := A.V u⁻¹ (D₀.block 2 s.Ω)
  flow := B.flow (by positivity : (0:ℝ) ≤ 2*1)
  bump := b
  short := hs
  smear K hm sub := by
    have aux := axis_average g pos B A action u⁻¹ D₀ b (by norm_num : (0:ℝ) < 2*1)
      hm (fun p hp => (sub p hp).2)
    rw [show D₀.block (2*1) = D₀.block 2 by rw [mul_one]] at aux
    exact aux
  region := timelikeRegion 1
  meas e _ := timelike_region_meas 1 e
  origin _ he _ hu := timelike_region_origin he.1 hu
  K := K
  kernel := k
  orbit := axisOrbit B A u
  strong := axis_strong B A u
  test := hk
  boost := by
    filter_upwards [self_mem_nhdsWithin,hk] with e he hv
    exact axis_column g B A action u he hv.1 _ _

#print axioms XuGap.Compose.axis_average
#print axioms XuGap.Compose.axis_column
end XuGap
