import ChargeLimit.HaarRegularPi

/-! One chart radius works simultaneously for every finite product of link groups. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

theorem common_regular :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ (E : Type) [Fintype E], ∃ P : Regular E, P.a = a := by
  obtain ⟨b,hb,h⟩ := radii
  let a := min 1 (b/2)
  have ha : 0 < a := lt_min one_pos (half_pos hb)
  have hab : a < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  refine ⟨a,ha,min_le_left _ _,?_⟩
  intro E _
  have one (x : Links E) (hx : x ∈ closedBall 1 a)
      (u : Space E) (hu : u ∈ closedBall 0 a) (i : E) : OK (x i,u i) :=
    h _ (component_dist (closedBall_subset_closedBall hab.le hx) i) _
      (component_dist (closedBall_subset_closedBall hab.le hu) i)
  refine ⟨⟨a,ha,fun u hu => ?_,fun x hx u hu => ?_,fun x hx u hu => ?_⟩,rfl⟩
  · exact funext fun i => (one 1 (mem_closedBall_self ha.le) u hu i).2.2.2.2.1
  · exact funext fun i => (one x hx u hu i).2.2.2.2.2
  apply product_ok
  have hg : closedBall (1:Links E) b ∈ 𝓝 x :=
    closedBall_mem_nhds_of_mem ((mem_closedBall.mp hx).trans_lt hab)
  have hv : closedBall (0:Space E) b ∈ 𝓝 u :=
    closedBall_mem_nhds_of_mem ((mem_closedBall.mp hu).trans_lt hab)
  filter_upwards [(continuous_fst.tendsto (x,u)).eventually hg,
    (continuous_snd.tendsto (x,u)).eventually hv] with q hq hq'
  exact fun i => h _ (component_dist hq i) _ (component_dist hq' i)

end ChargeLimit.LocalHaar
