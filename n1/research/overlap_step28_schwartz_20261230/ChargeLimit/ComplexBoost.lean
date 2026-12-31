import ChargeLimit.Rapidity
import ChargeLimit.Slice

/-! Entire continuation of the rapidity matrix, in the same
coordinates as the joint tube. The quarter turns exchange axes
2 and 3 up to unit complex factors. -/
noncomputable section
open Paper Complex Matrix
open scoped Real
namespace ChargeLimit.Wedge
open Physical Frames Ordered
variable {k : ℕ}

def motion (t : ℂ) (x : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![x 0,x 1,cosh t * x 2 - sinh t * x 3,cosh t * x 3 - sinh t * x 2]

def move (t : ℂ) (z : ComplexPoints k) : ComplexPoints k := fun i => motion t (z i)

def tensor (t : ℂ) (i j : Fin 4) := motion t (Pi.single j 1) i

@[simp] lemma motion_zero (x : Fin 4 → ℂ) : motion 0 x = x := by
  funext i
  fin_cases i <;> simp [motion]

@[simp] lemma move_zero (z : ComplexPoints k) : move 0 z = z := funext fun _ => motion_zero _

lemma motion_analytic (x : Fin 4 → ℂ) : Differentiable ℂ (fun t => motion t x) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [motion]

lemma move_analytic (z : ComplexPoints k) : Differentiable ℂ (fun t => move t z) :=
  differentiable_pi.mpr fun i => motion_analytic (z i)

lemma tensor_analytic (i j : Fin 4) : Differentiable ℂ (fun t => tensor t i j) :=
  differentiable_pi.mp (motion_analytic _) i

lemma move_continuous (t : ℂ) : Continuous (move (k:=k) t) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases j <;> simp [move,motion] <;> fun_prop

lemma motion_real (t : ℝ) (x : X) (i : Fin 4) :
    motion t (fun j => (x j:ℂ)) i = ↑(L (boost t) x i) := by
  rw [boost_action]
  fin_cases i <;> simp [motion, realAction]

lemma tensor_real (t : ℝ) (i j : Fin 4) : tensor t i j = (lorentz (boost t) i j:ℂ) := by
  rw [← L_col,← motion_real]
  have he : (fun a => ((EuclideanSpace.single j (1:ℝ) a:ℝ):ℂ)) = Pi.single j 1 := by
    funext a
    by_cases ha : a = j
    · subst a; simp
    simp [ha]
  rw [he,tensor]

def way (b : Bool) : ℝ := if b then 1 else -1
def quarter (b : Bool) := ((way b * (π/2):ℝ):ℂ) * I
def swap : Equiv.Perm (Fin 4) := Equiv.swap 2 3

lemma way_sq (b : Bool) : way b * way b = 1 := by cases b <;> simp [way]

lemma cosh_quarter (b : Bool) : cosh (quarter b) = 0 := by
  cases b <;> simp [quarter,way,cosh_mul_I]

lemma sinh_quarter (b : Bool) : sinh (quarter b) = (way b:ℂ) * I := by
  cases b <;> simp [quarter,way,sinh_mul_I]

def phase (b : Bool) (i : Fin 4) : ℂ :=
  if i = 2 ∨ i = 3 then -((way b:ℂ)*I) else 1

lemma phase_norm (b : Bool) (i : Fin 4) : ‖phase b i‖ = 1 := by
  cases b <;> unfold phase <;> split <;> simp [way]

lemma tensor_quarter (b : Bool) (i j : Fin 4) :
    tensor (quarter b) i j = if i = swap j then phase b j else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [tensor,motion,cosh_quarter,sinh_quarter,swap,phase,Equiv.swap_apply_def]

end ChargeLimit.Wedge
