import ChargeLimit.GRJoint

/-! A uniform background shifts the charged momentum by an integer weight times the physical amplitude. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open Complex (I)
open RealWave (R W G Q link corners energy)
variable {p q : Fin 4} {x y : ℂ}

def wt : Root → ℤ := ![-1,1,0]
def shift (c : Root) (i : Fin 4) (t : ℝ) (u : Space) := u + ((wt c:ℝ)*t) • axis i
def angle (t : ℝ) : ℂ := ((-1/2:ℝ)*t:ℝ)
def rot (c : Root) (t : ℝ) (x : ℂ) := Complex.exp ((charge c:ℂ)*I * (angle t*x))

lemma weights (c : Root) : (wt c:ℝ) = charge c * (-1/2) := by
  fin_cases c <;> norm_num [wt,charge]

lemma phase_shift (c : Root) (i : Fin 4) (t : ℝ) (u : Space) (a : Fin 4) :
    z 1 (shift c i t u) a = rot c t (inc a i) * z 1 u a := by
  simp only [shift,z,one_smul]
  change Screening.phaseOf ((u+_) a) = _ * Screening.phaseOf (u a)
  rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Infrared.axis_apply,Screening.phase_add,
    mul_comm,weights]
  congr 1
  rw [Screening.phaseOf,rot,angle]
  congr 1
  by_cases e : a = i <;> simp [inc,e]
  ring

lemma rot_zero (c : Root) (t : ℝ) : rot c t 0 = 1 := by simp [rot]

lemma transport_eq (i m n : Fin 4) :
    transport i 1 0 m n = ![0,inc m i,inc n i,0] := by
  funext p
  fin_cases p <;> simp [transport,z,Dispersion.phase]

lemma leg_eq (c : Root) (i : Fin 4) (t : ℝ) (u : Space) (a m n p : Fin 4) :
    leg 1 (shift c i t u) a m n p =
      rot c t (transport i 1 0 m n p) * leg 1 u a m n p := by
  rw [transport_eq]
  fin_cases p <;> simp [leg,phase_shift,rot_zero,mul_assoc]

lemma star_transport (i m n p : Fin 4) :
    star (transport i 1 0 m n p) = transport i 1 0 m n p := by
  rw [transport_eq]
  fin_cases p <;> simp [inc]

end ChargeLimit.VectorLoop.Holonomy
