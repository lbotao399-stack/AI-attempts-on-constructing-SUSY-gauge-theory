import ChargeLimit.FreeGramPair

/-! Evaluation along the negative time axis. The signs of the electric components cancel the two clock factors. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

def pole : Space := tick (-1)

def sign (i : Fin 4) : ℂ := if i = 3 then -1 else 1

lemma sign_mul (i : Fin 4) : sign i * sign i = 1 := by
  simp [sign]; split <;> simp

lemma pole_ne : pole ≠ 0 := by
  intro h
  have hh := congrArg (fun x : Space => x 3) h
  simp [pole] at hh

lemma axis_coord (i : Fin 4) : Born.coord pole i = if i = 3 then -1 else 0 := by
  simp [Born.coord,pole,tick,apply_ite Complex.ofReal]

lemma axis_radius : Born.radius pole = 1 := by
  simp [Born.radius,pole,tick]

lemma axis_slash : Born.slash pole = -gamma 3 := by
  simp [Born.slash,axis_coord,ite_smul]

lemma axis_spin : Born.spinLine pole * gamma 3 = -(1:Mat) := by
  rw [Born.spinLine,axis_slash,Born.rad,axis_radius,one_pow,inv_one,one_smul,
    Matrix.neg_mul,square]

lemma axis_reflected (i k : Fin 4) :
    Born.reflected pole i k = if i = k then sign k else 0 := by
  rw [Born.reflected,axis_radius,axis_coord,axis_coord,Born.delta,sign]
  split_ifs <;> subst_vars <;> first | contradiction | norm_num

lemma clock_square (d : Cube.Pair) :
    sign d.val.1 * sign d.val.2 = clock d * clock d := by
  by_cases h : d.val.1 = 3 <;> by_cases k : d.val.2 = 3 <;>
    simp [sign,clock,label,timeFactor,h,k]

end ChargeLimit.FreeGram
