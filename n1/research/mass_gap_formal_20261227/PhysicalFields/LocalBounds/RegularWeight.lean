import LocalBounds.BandLaw
import LocalBounds.RegularImage

/-! The regular point family uses precisely the original finite energy
compressions. A comparison on four simultaneously cut vectors extends
to this family on the full smooth domain. -/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

variable {r e j' : ℝ} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D}


def Compose.regularFamily (F : PointFamily m Λ) : PointFamily m Λ where
  grade := F.grade
  motion := F.motion
  parity := F.parity
  dual := F.dual
  involutive := F.involutive
  parity_dual := F.parity_dual
  point i := (F.point i).regular
  conjugate i := Point.regular_dual (F.conjugate i)
  graded := F.grade_regular

theorem Compose.regular_blocks (F : PointFamily m Λ) (i : Λ) :
    ((regularFamily F).point i).block = (F.point i).block :=
  funext (F.point i).regular_block

include g pos unit mul strong motion in
theorem Compose.regular_weight (hn : ‖n‖ = 1) (P : Point s)
    (law : bandLaw s T n j P.block) :
    spinWeight T n j P.regular := by
  intro e he u v x y hx hy
  obtain ⟨bands,U,hU⟩ := boost_core g pos T unit mul strong motion hn he.1
  have ratio : 0 < e+1/e := by have := he.1; positivity
  have eqU : U u = x := Subtype.ext ((hU u).symm.trans hx)
  have eqV : U v = y := Subtype.ext ((hU v).symm.trans hy)
  rw [← eqU,← eqV]
  rw [regular_table m P,regular_table m P]
  let B := tableValue m P 0
  refine tendsto_nhds_unique (((weight_limit (P.order+3) s u).inner (𝕜:=ℂ)
    ((B.continuous.tendsto _).comp (weight_limit (P.order+3) s v)))) ?_
  refine ((((image_weight bands ratio hU (P.order+3) u).inner (𝕜:=ℂ)
    ((B.continuous.tendsto _).comp (image_weight bands ratio hU (P.order+3) v))).const_mul
      (packetWeight j e)).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hp : 0 < (i:ℝ) := by exact_mod_cast hi
  let f := max (i:ℝ) ((e+1/e)*i)
  have hf : 0 < f := hp.trans_le (le_max_left _ _)
  have small (z : D) : s.P i (s.trunc i z) = (s.trunc i z:H) := by
    rw [s.trunc_cut hi]
    exact s.cut.core_fixed hp.le z
  have big (z : D) : s.P f (s.trunc i z) = (s.trunc i z:H) := by
    exact (congrArg (s.P f) (small z).symm).trans
      ((s.nest hp.le (le_max_left _ _) _).trans (small z))
  have image (z : D) : s.P f (U (s.trunc i z)) = (U (s.trunc i z):H) := by
    rw [← hU]
    have q := bands i hp (s.trunc i z) (small z)
    exact (congrArg (s.P f) q.symm).trans
      ((s.nest (mul_pos ratio hp).le (le_max_right _ _) _).trans q)
  have a := law e he _ _ _ _ (hU (s.trunc i u)) (hU (s.trunc i v))
    f hf (big u) (big v) (image u) (image v)
  rw [Point.matrix _ hf,Point.matrix _ hf,
    show s.cut.core hf.le (s.trunc i u) = s.trunc i u from Subtype.ext (big u),
    show s.cut.core hf.le (s.trunc i v) = s.trunc i v from Subtype.ext (big v),
    show s.cut.core hf.le (U (s.trunc i u)) = U (s.trunc i u) from Subtype.ext (image u),
    show s.cut.core hf.le (U (s.trunc i v)) = U (s.trunc i v) from Subtype.ext (image v)] at a
  change packetWeight j e * ⟪_,tableValue m P 0 _⟫_ℂ = ⟪_,tableValue m P 0 _⟫_ℂ
  rw [table_on_band m P hf (big u) (big v),table_on_band m P hf (image u) (image v)]
  exact a.symm


include g pos unit mul strong motion in
theorem Compose.regular_label (hn : ‖n‖ = 1) {i : Λ}
    (law : bandLaw s T n j ((regularFamily F).point i).block) :
    spinWeight T n j ((regularFamily F).point i) := by
  rw [regular_blocks] at law
  exact regular_weight g pos T unit mul strong motion hn (F.point i) law

#print axioms XuGap.Compose.regular_blocks
#print axioms XuGap.Compose.regular_weight
#print axioms XuGap.Compose.regular_label
end XuGap
