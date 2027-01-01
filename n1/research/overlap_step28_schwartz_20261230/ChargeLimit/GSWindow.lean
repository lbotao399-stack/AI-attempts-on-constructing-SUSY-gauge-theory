import ChargeLimit.GSCost

/-! A positive common amplitude window at each finite period, with any prescribed error tolerances and no zero determinants. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Secant

open Matrix
open Screening (Sites mesh mesh_pos)
open RealWave (R W G Q energy link corners waves)
variable {N : ℕ+} {i j a b k l : Fin 4} {c : Root}
  {x y : Lattice N} {h t m : ℝ} {f : Sites N} {s : Bool}
open Fluctuation (pf)
open HardStep (mode)
open BoxLaw (matterRatio)
open Thermal.Vacuum (logPf curvature secant)
variable {w : SU2 → ℝ}
variable {ε : ℝ}

def Regular (N : ℕ+) (i j : Fin 4) (m t : ℝ) : Prop :=
  live N i j (mesh N*m) 0 ∧ live N i j (mesh N*m) t ∧ Positive N i j t ∧
  0 < matterRatio i j N t ∧ 0 < cost N i j t

def Within (N : ℕ+) (m ε t : ℝ) : Prop :=
  ∀ i j, i ≠ j → Regular N i j m t ∧
    |gauge N i j m t - Holonomy.gauge N i j m| < ε ∧
    |joint N i j m t - Holonomy.combined N i j m| < ε

lemma Regular.near (hn : 1 < N.val) (e : i ≠ j) (hm : 0 < m) :
    ∀ᶠ t in 𝓝[≠] 0, Regular N i j m t := by
  have he := live_near N i j (mul_ne_zero (mesh_pos N).ne' hm.ne')
  have hc := (wilson N e).eventually (lt_mem_nhds (Screening.cost_pos hn))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (Secant.near N i j).filter_mono nhdsWithin_le_nhds,hc] with t hl hp ht
  refine ⟨he.self_of_nhds,hl,hp,?_,?_⟩
  · exact div_pos (mul_pos (hp.2 false) (hp.2 true)) (pow_pos hp.1 _)
  by_contra! h
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg t))) ht

theorem near_all (hn : 1 < N.val) (hm : 0 < m) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] 0, Within N m ε t := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact Eventually.of_forall fun _ h => (h he).elim
  filter_upwards [Regular.near hn he hm,Metric.tendsto_nhds.mp (gauge_fixed hn he hm) ε hε,
    Metric.tendsto_nhds.mp (joint_fixed hn he hm) ε hε] with t hr hg hj
  rw [Real.dist_eq] at hg hj
  exact fun _ => ⟨hr,hg,hj⟩

end ChargeLimit.VectorLoop.Secant
