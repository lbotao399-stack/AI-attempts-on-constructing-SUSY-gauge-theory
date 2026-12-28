import TwistTime

/-!
# The undivided vacuum at fixed held links
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {K : ℕ} {U : Config S.n} {B D : ℝ} {s : Selection}
variable {d : Band U B} {m : ℕ} {Z : Reading d m}
variable {L : List Stencil} {z : Increments S.n} {b e : ℝ}
variable {x W R J r C a : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e}
variable {q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)}
variable {V : Config S.n}
variable {v₀ : VacuumTime S C a r W}
variable {t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}

def VacuumTime.band (a₀ : VacuumTime S C a r W)
    (t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (k : ℕ) (y : ConnectedRows S.n C a) :
    Band V (vacuumB C a) :=
  sampledBand k vacuumD_pos.le (vacuum_loops t) a₀.sign (vacuumStationary y t a₀.large.1)

theorem vacuum_chart (h : VacuumTime S C a r W)
    (t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (k : ℕ) (y : ConnectedRows S.n C a) :
    FlatControl (h.band t k y) vacuumD :=
  flat_control h.large vacuum_path t vacuumD_pos.le (vacuum_loops t) _

theorem vacuum_order (h : VacuumTime S C a r W)
    (t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (k : ℕ) (y : ConnectedRows S.n C a) :
    ∃ m, ∃ T : Reading (h.band t k y) m, Nonempty (Ordered T) := by
  refine reading_exists (h.band t k y) (flat_inj (d:=h.band t k y) (vacuum_chart h t k y).floor) ?_
  have p := vacuumD_pos
  have l := loss_ready h.sign
  exact native_commute (occupied_real (by positivity) (vacuum_loops t) (by linarith only [l]) k)

structure Unmarked (v₀ : VacuumTime S C a r W)
    (t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (b : ℝ) where
  width : ℕ
  rows : ConnectedRows S.n C a
  regular : WordSum S.n
  price : wordCost (vacuumRadius (v₀.band t width rows) vacuumD) regular ≤
    W*((S.n:ℝ)^4*(unitGrowth S.x/S.x))
  exponent : ℝ
  lower : -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ exponent
  original : ∀ m, ∀ Z : Reading (v₀.band t width rows) m, Ordered Z →
    Tendsto (fun l => Real.exp exponent * (vacuumPart Z regular l).re) atTop (𝓝 b)

def vacuumMargin (S : MagneticScales) := S.gauge * (flatVolume S.n/2)

theorem vacuum_margin (S : MagneticScales) : 0 < vacuumMargin S :=
  mul_pos S.gauge_pos (half_pos (flat_volume_pos _))

theorem vacuum_lower (z : Unmarked v₀ t b) : vacuumMargin S ≤ b := by
  obtain ⟨m,T,⟨o⟩⟩ := vacuum_order v₀ t z.width z.rows
  obtain ⟨c,h,a⟩ := vacuum_converges (vacuum_chart v₀ t z.width z.rows) o (z.price.trans v₀.small)
  have e := tendsto_nhds_unique (z.original m T o)
    (((Complex.continuous_re.tendsto c).comp h).const_mul (Real.exp z.exponent))
  rw [e]
  exact mul_le_mul (Real.exp_le_exp.mpr z.lower) a (half_pos (flat_volume_pos _)).le (Real.exp_pos _).le

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.vacuum_chart
#print axioms XuGap.MagneticGrid.vacuum_order
#print axioms XuGap.MagneticGrid.vacuum_margin
#print axioms XuGap.MagneticGrid.vacuum_lower
