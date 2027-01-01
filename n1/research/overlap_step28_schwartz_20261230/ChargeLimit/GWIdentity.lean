import ChargeLimit.GWPure

/-! Pure background phases on the two Wilson insertions telescope to the two positive-link origins. -/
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

lemma Pure.neighbor (hf : Pure f i t g) (c : Root) (x : Lattice N) (a : Fin 4) :
    Complex.exp ((charge c:ℂ) * Complex.I * link f i t x a) =
      phase c g x * star (phase c g (x+unitStep a)) := by
  rw [hf,star_phase,phase,← Complex.exp_add,mul_sub,sub_eq_add_neg]

lemma Pure.pair (hf : Pure f i t g) (c : Root) (x : Lattice N) (m n p q : Fin 4) :
    let v := prefixAngles (corners f i t x m n)
    ordered (acted (v p) (leftColor c)) (acted (v q) (rightColor c)) (v 3) p q =
      phase c g (origin x m n p) * star (phase c g (origin x m n q)) := by
  dsimp only
  rw [transported_trace,hf.prefix,hf.prefix,hf.prefix,
    show origin x m n 3 = x from rfl,sub_self,factor,Complex.sin_zero,
    Complex.cos_zero,mul_zero,sub_zero,mul_one,star_phase,phase,← Complex.exp_add]
  congr 1
  ring

def face (f : Sites N) (i : Fin 4) (c : Root) (t : ℝ) (x k l : Lattice N) (a b m n : Fin 4) :=
  hessian (corners f i t x m n) (row c 1 (momentum k) a m n) (column c 1 (momentum l) b m n)

lemma Pure.face (hf : Pure f i t g) (c : Root) (x k l : Lattice N) (a b m n : Fin 4) :
    FlatGauge.face f i c t x k l a b m n =
      ∑ p, ∑ q, star (leg 1 (momentum k) a m n p) * leg 1 (momentum l) b m n q *
        (phase c g (origin x m n p) * star (phase c g (origin x m n q))) := by
  rw [FlatGauge.face,exponential_hessian,pairing]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [lifted,lifted,row,column,acted_scale,acted_scale,ordered_scale,hf.pair]

end ChargeLimit.VectorLoop.FlatGauge
