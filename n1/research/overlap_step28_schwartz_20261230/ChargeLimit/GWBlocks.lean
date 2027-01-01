import ChargeLimit.GWEdge
import ChargeLimit.GWIdentity

/-! Resolve each rectangular gradient and Wilson block into a finite sum of operators joining two link origins. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FlatGauge

open Matrix
open Infrared (z)
open FiniteDet (momentum coeff signal)
open Screening (Sites mesh)
open RealWave (R W G Q energy link corners)
variable {N : ℕ+} {i j a b m n p q : Fin 4} {c : Root}
  {k l x y : Lattice N} {h t : ℝ} {f g : Sites N}
variable {α : Lattice N → ℂ} {U : Mat (Lattice N) (Lattice N)}

lemma pure_zero (f : Sites N) (i : Fin 4) : Pure f i 0 0 := by
  intro x a
  simp [link,RealWave.angle]

lemma Pure.R_eq (hf : Pure f i t g) (c : Root) (a : Fin 4) :
    block (R f i c t) a () =
      ∑ x : Lattice N, scale N • (edge c g x x - edge c g x (x+unitStep a)) := by
  ext k l
  simp only [block,R,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    edge,step,hf.neighbor,show ∀ x, phase c g x * star (phase c g x) = 1 by
      intro x; rw [mul_comm,phase_unit]]
  exact Finset.sum_congr rfl fun x _ => by unfold coeff χ scale; ring

def amplitude (N : ℕ+) (a b m n p q : Fin 4) :=
  scale N / 2 * star (leg 1 0 a m n p) * leg 1 0 b m n q

lemma Pure.term (hf : Pure f i t g) (c : Root) (a b m n : Fin 4) (k l x : Lattice N) :
    coeff k l x * FlatGauge.face f i c t x k l a b m n / 2 =
      ∑ p, ∑ q, amplitude N a b m n p q *
        edge c g (origin x m n p) (origin x m n q) k l := by
  rw [hf.face]
  simp only [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hp := congrArg star (insert k x a m n p)
  simp only [star_mul'] at hp
  have hq := insert l x b m n q
  rw [amplitude,edge,of_apply]
  change scale N * (star (χ k x) * χ l x) * _ / 2 = _
  have he := congrArg₂ (· * ·) hp hq
  linear_combination scale N / 2 *
    (phase c g (origin x m n p) * star (phase c g (origin x m n q))) * he

end ChargeLimit.VectorLoop.FlatGauge
