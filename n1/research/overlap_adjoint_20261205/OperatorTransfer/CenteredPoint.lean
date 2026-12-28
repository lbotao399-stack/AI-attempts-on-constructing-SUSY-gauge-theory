import ClosedCuts
import LocalBounds.OrderedLocal
import LocalBounds.TimeLine

/-!
# Even point blocks belong to the closed space

Start with the actual shrinking time smears. For each fixed local
preparation, every fixed translate of the spatial ray eventually
separates the supports. There is no bound on the preparation size.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose
variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} {a : Λ} (g : Generators m)
    (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

theorem far_box {R : ℝ} (hr : 0 < R) (x : Momentum) :
    ∀ᶠ j : ℕ in atTop, Apart (diamond (coordinates (spaceRay j + x)) 1) (box R) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1 + 3*R + |x 0| - x 1))] with j hj
  have sep : Apart (diamond (coordinates (spaceRay j + x)) 1) (diamond 0 (3*R)) := by
    apply diamond_apart
    refine ⟨0,?_⟩
    change 1 + 3*R + |(0:ℝ)+x 0-0| < |(j:ℝ)+x 1-0|
    rw [zero_add,sub_zero,sub_zero]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  intro y hy z hz
  apply sep y hy z
  change |z 0| ≤ R ∧ ‖space z‖ ≤ R at hz
  simpa only [diamond,mem_setOf_eq,Pi.zero_apply,map_zero,sub_zero] using
    (show |z 0| + ‖space z‖ < 3*R by linarith [hz.1,hz.2])

theorem time_center (A : Point s) (hz : A.form s.Ω s.Ω = 0) (j : ℕ) :
    ⟪s.Ω,(siteRead g pos A j 0).act s.Ω⟫_ℂ = 0 := by
  change ⟪s.Ω,(Chart.line 0).smear g pos A (siteTest j) s.Ω⟫_ℂ = _
  have h (x) : m.move x s.Ω = s.Ω := Subtype.ext (ground_fixed g _)
  have h₀ : A.regular.form s.Ω s.Ω = 0 :=
    (A.regular_fixed zero_le_one (s.fix zero_le_one) (s.fix zero_le_one)).trans hz
  rw [Chart.weak]
  simp only [h,h₀,mul_zero,integral_zero]

theorem remote_time (loc : P.Local g pos t) (ha : P.parity a = false)
    (j : ℕ) (w : List (Λ × t.compact)) :
    remote m (siteRead g pos (P.point a) j 0) ((P.build g pos t loc).word w) := by
  let F := P.build g pos t loc
  obtain ⟨R,hr,hw⟩ := F.word_local w
  intro x
  filter_upwards [far_box hr x] with n hn
  let y := coordinates (spaceRay n + x)
  have h : shifted m y (siteRead g pos (P.point a) j 0) =
      siteRead g pos (P.point a) j y := by
    simpa only [zero_add] using line_shift g pos (P.point a) 0 y (siteTest j)
      (B := siteRead g pos (P.point a) j 0) (C := siteRead g pos (P.point a) j (0+y)) rfl rfl
  rw [h]
  apply Subtype.ext
  have sep (f : t.compact) (hf : tsupport (t.val f) ⊆ diamond y 1) :
      Chart.spacetime.smear g pos (P.point a) (t.schwartz f) * (F.word w).act =
        (1:ℂ) • ((F.word w).act * Chart.spacetime.smear g pos (P.point a) (t.schwartz f)) := by
    rw [one_smul]
    have hc := F.even_commute hw (show F.parity a = false from ha) f.property
      (fun z hz u hu => hn z (hf hz) u hu)
    rw [F.read_eq _ f.property] at hc
    exact congrArg Ops.act hc.eq
  have inside (r : ℝ) (hr : siteTest j r ≠ 0) : y+r • basis 0 ∈ diamond y 1 := by
    have a := site_inside 0 (R:=0) (by simp) j r hr
    simpa [diamond,add_sub_cancel_left] using a
  have c := to_time_line g pos (P.point a) (siteTest j) t (diamond_open y 1)
    ⟨_,(F.word w).pair⟩ 1 sep y inside
  rw [one_smul] at c
  exact c

theorem closed_point (loc : P.Local g pos t) (ha : P.parity a = false)
    (hz : (P.point a).form s.Ω s.Ω = 0) (he : 0 < e) :
    (P.point a).block e ∈ closedCuts (P.build g pos t loc) e := by
  have ht := site_cut_limit g pos (P.point a) he 0
  rw [Translations.origin] at ht
  apply (cut_closed _ _).mem_of_tendsto ht
  exact Eventually.of_forall fun j => cut_mem_closed
    ⟨time_center g pos _ hz j,remote_time g pos loc ha j⟩ e

#print axioms XuGap.EnergyUnits.far_box
#print axioms XuGap.EnergyUnits.time_center
#print axioms XuGap.EnergyUnits.remote_time
#print axioms XuGap.EnergyUnits.closed_point
end EnergyUnits
end XuGap
