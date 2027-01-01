import ChargeLimit.GRJoint

/-! Weyl reflection reverses the angle in the charged gradient and in each ordered pair of Wilson insertions. -/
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

def flip := Equiv.swap (0:Root) 1

lemma flip_charge (c : Root) : charge (flip c) = -charge c := by
  fin_cases c <;> norm_num [flip,Equiv.swap_apply_def,charge]

lemma link_neg (f : Sites N) (i : Fin 4) (t : ℝ) (x : Lattice N) (a : Fin 4) :
    link f i (-t) x a = -link f i t x a := by
  simp [link,RealWave.angle]

lemma corners_neg (f : Sites N) (i : Fin 4) (t : ℝ) (x : Lattice N) (a b : Fin 4) :
    corners f i (-t) x a b = -corners f i t x a b := by
  funext p
  fin_cases p <;> simp [corners,link_neg]

lemma prefix_neg (v : Vec) (p : Fin 4) : prefixAngles (-v) p = -prefixAngles v p := by
  fin_cases p <;> simp [prefixAngles] <;> ring

lemma R_flip (f : Sites N) (i : Fin 4) (c : Root) (t : ℝ) :
    R f i c (-t) = R f i (flip c) t := by
  simp only [R,link_neg,flip_charge,Complex.ofReal_neg,neg_mul,mul_neg]

lemma ordered_flip (c : Root) (x y z : ℂ) (p q : Fin 4) :
    ordered (acted (-x) (leftColor c)) (acted (-y) (rightColor c)) (-z) p q =
      ordered (acted x (leftColor (flip c))) (acted y (rightColor (flip c))) z p q := by
  rw [transported_trace,transported_trace,flip_charge]
  simp only [factor,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg]
  congr 2 <;> ring

theorem W_flip (f : Sites N) (i : Fin 4) (c : Root) (t : ℝ) :
    W f i c (-t) = W f i (flip c) t := by
  ext a b
  simp only [W,of_apply,faces,corners_neg,exponential_hessian,pairing,lifted,row,column,
    prefix_neg,acted_scale,ordered_scale,ordered_flip]

end ChargeLimit.VectorLoop.Secant
