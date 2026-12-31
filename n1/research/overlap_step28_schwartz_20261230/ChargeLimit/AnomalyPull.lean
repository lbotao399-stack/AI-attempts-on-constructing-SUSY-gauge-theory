import ChargeLimit.AnomalyOperators

/-! Differential operators acting separately on both arguments of
a real bilinear distribution pairing. Pullback reverses products. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
abbrev Form := Test →ₗ[ℝ] Test →ₗ[ℝ] ℂ
abbrev Operator := Module.End ℝ Form
variable {C : Form}

def left : EndTest →ₗ[ℝ] Operator where
  toFun a :=
    { toFun := fun C => C.comp a
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_add' a b := LinearMap.ext fun C => LinearMap.ext fun f => C.map_add (a f) (b f)
  map_smul' r a := LinearMap.ext fun C => LinearMap.ext fun f => C.map_smul r (a f)

def right : EndTest →ₗ[ℝ] Operator where
  toFun a :=
    { toFun := fun C => (C.flip.comp a).flip
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_add' a b := LinearMap.ext fun C => LinearMap.ext fun f =>
    LinearMap.ext fun g => (C f).map_add (a g) (b g)
  map_smul' r a := LinearMap.ext fun C => LinearMap.ext fun f =>
    LinearMap.ext fun g => (C f).map_smul r (a g)

def total := left + right

lemma left_mul (a b : EndTest) : left a * left b = left (b * a) := rfl
lemma right_mul (a b : EndTest) : right a * right b = right (b * a) := by
  exact LinearMap.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

lemma swap (a b : EndTest) : left a * right b = right b * left a := by
  exact LinearMap.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

lemma left_one : left 1 = 1 := by
  exact LinearMap.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

lemma right_one : right 1 = 1 := by
  exact LinearMap.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

lemma total_apply (a : EndTest) (C : Form) (f g : Test) :
    total a C f g = C (a f) g + C f (a g) := rfl

lemma total_lie (a b : EndTest) :
    total a * total b - total b * total a = total (b * a - a * b) := by
  simp only [total,LinearMap.add_apply,add_mul,mul_add,swap,left_mul,right_mul,map_sub]
  abel

end ChargeLimit.Anomaly
