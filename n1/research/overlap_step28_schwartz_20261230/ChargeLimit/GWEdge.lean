import ChargeLimit.GWTwist
import ChargeLimit.GWPure

/-! A scalar matrix element joining two sites is unitarily equivalent to its zero-potential value, also when the sites coincide. -/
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

def test (U : Mat (Lattice N) (Lattice N)) (k l : Lattice N) :
    Mat (Lattice N) (Lattice N) →ₗ[ℂ] ℂ where
  toFun X := press U X k l
  map_add' X Y := by simp [press,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a X := by
    simp only [press,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

def edge (c : Root) (g : Sites N) (x y : Lattice N) : Mat (Lattice N) (Lattice N) :=
  of fun p q => star (χ p x) * χ q y * (phase c g x * star (phase c g y))

lemma zero_phase (c : Root) (x : Lattice N) : phase c 0 x = 1 := by simp [phase]

lemma conjugate_action (α : Lattice N → ℂ) (x k : Lattice N) :
    (∑ l, star (Uop α l k) * star (χ l x)) = star (χ k x) * star (α x) := by
  simpa only [star_sum,star_mul] using congrArg star (action α x k)

lemma test_edge (c : Root) (g : Sites N) (x y k l : Lattice N) :
    test (Uop (phase c g)) k l (edge c g x y) = edge c 0 x y k l := by
  change press (Uop (phase c g)) _ _ _ = _
  let α := phase c g
  have he : press (Uop α) (edge c g x y) k l =
      (∑ p, star (Uop α p k) * star (χ p x)) * (∑ q, χ q y * Uop α q l) *
        (α x * star (α y)) := by
    rw [press,Finset.sum_mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by rw [edge,of_apply]; unfold α; ring
  rw [he,conjugate_action,action,edge,of_apply,zero_phase,zero_phase,star_one,mul_one,mul_one]
  have hx := phase_unit c g x
  have hy := phase_unit c g y
  unfold α
  linear_combination star (χ k x) * χ l y * (star (phase c g y) * phase c g y) * hx +
    star (χ k x) * χ l y * hy

end ChargeLimit.VectorLoop.FlatGauge
