import ChargeLimit.GSVector
import ChargeLimit.GSMatter

/-! At fixed period, finite determinant logarithms and the finite Pfaffian ratio divided by the actual Wilson action tend to the joint response. -/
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

def cost (N : ℕ+) (i j : Fin 4) (t : ℝ) :=
  Screening.bare (path N i j false t) + Screening.bare (path N i j true t)

def gauge (N : ℕ+) (i j : Fin 4) (m t : ℝ) :=
  sum N i j (mesh N*m) t / cost N i j t

def joint (N : ℕ+) (i j : Fin 4) (m t : ℝ) :=
  (sum N i j (mesh N*m) t - Real.log (matterRatio i j N t)) / cost N i j t

lemma wilson (N : ℕ+) (e : i ≠ j) :
    Tendsto (fun t => cost N i j t / t^2) (𝓝[≠] 0) (𝓝 (Screening.wilsonCost N)) :=
  Screening.wilson_limit (opposite N) e

lemma quotient {A B : ℝ → ℝ} {a b : ℝ}
    (ha : Tendsto (fun t => A t / t^2) (𝓝[≠] 0) (𝓝 a))
    (hb : Tendsto (fun t => B t / t^2) (𝓝[≠] 0) (𝓝 b)) (hn : 0 < b) :
    Tendsto (fun t => A t / B t) (𝓝[≠] 0) (𝓝 (a/b)) := by
  refine (ha.div hb hn.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : t ≠ 0 := ht
  rw [Pi.div_apply,div_div_div_cancel_right₀ (pow_ne_zero 2 h)]

theorem gauge_fixed (hn : 1 < N.val) (e : i ≠ j) (hm : 0 < m) :
    Tendsto (gauge N i j m) (𝓝[≠] 0) (𝓝 (Holonomy.gauge N i j m)) :=
  quotient (variation N i j (mul_ne_zero (mesh_pos N).ne' hm.ne')) (wilson N e)
    (Screening.cost_pos hn)

theorem joint_fixed (hn : 1 < N.val) (e : i ≠ j) (hm : 0 < m) :
    Tendsto (joint N i j m) (𝓝[≠] 0) (𝓝 (Holonomy.combined N i j m)) := by
  apply quotient (B:=cost N i j) (A:=fun t =>
    sum N i j (mesh N*m) t - Real.log (matterRatio i j N t))
    _ (wilson N e) (Screening.cost_pos hn)
  simp only [sub_div]
  exact (variation N i j (mul_ne_zero (mesh_pos N).ne' hm.ne')).sub (logarithm N i j)

end ChargeLimit.VectorLoop.Secant
