import TotalJets.Result

/-! # First variations of a polynomial change of variables -/

noncomputable section
namespace TensorJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag TotalJets
variable {i j k l r a b : Fin 4} {ds : List (Fin 4)} {m t : ℕ}
variable {V W : Label}
open LatticeGap.Smooth
variable {Φ : Smooth} {x y : R4} {c : Fin 3}
variable {w v : R4 → Fin 3 → ℂ}

/-! Expression language for the first and second spatial derivatives of a polynomial coordinate change. -/

/-- A linear combination of covariant jets, with multipliers for the
first and second derivatives of the displacement. -/
inductive JetExpr
  | leaf : Letter → JetExpr
  | zero : JetExpr
  | plus : JetExpr → JetExpr → JetExpr
  | lin : JetExpr → JetExpr
  | quad : JetExpr → JetExpr

open JetExpr

def tick (i k : Fin 4) (e : JetExpr) : JetExpr := if k = i then e else zero

/-- Differentiate the pulled-back expression in coordinate `k`. -/
def step (i j k : Fin 4) : JetExpr → JetExpr
  | leaf x => plus (leaf (x.der k)) (tick i k (lin (leaf (x.der j))))
  | zero => zero
  | plus e f => plus (step i j k e) (step i j k f)
  | lin e => plus (lin (step i j k e)) (tick i k (quad e))
  | quad e => quad (step i j k e)

def tensor (i j ρ σ : Fin 4) : JetExpr :=
  plus (leaf (.curv [] ρ σ)) (plus
    (tick i ρ (lin (leaf (.curv [] j σ))))
    (tick i σ (lin (leaf (.curv [] ρ j)))))

def drag (i j : Fin 4) : Letter → JetExpr
  | .gluino ds α => ds.foldr (step i j) (leaf (.gluino [] α))
  | .curv ds ρ σ => ds.foldr (step i j) (tensor i j ρ σ)

theorem drag_der (i j k : Fin 4) (x : Letter) :
    drag i j (x.der k) = step i j k (drag i j x) := by
  cases x <;> rfl

def emit (s t : ℂ) (c : Fin 3) : JetExpr → Raw
  | leaf x => FreeAlgebra.ι ℂ (x,c)
  | zero => 0
  | plus e f => emit s t c e + emit s t c f
  | lin e => s • emit s t c e
  | quad e => t • emit s t c e

def linearTerm (c : Fin 3) : JetExpr → Raw
  | leaf _ | zero | quad _ => 0
  | plus e f => linearTerm c e + linearTerm c f
  | lin e => emit 0 0 c e

def quadraticTerm (c : Fin 3) : JetExpr → Raw
  | leaf _ | zero | lin _ => 0
  | plus e f => quadraticTerm c e + quadraticTerm c f
  | quad e => emit 0 0 c e

section
open JetExpr
variable {e : JetExpr} {s u : ℝ}

/-! The zeroth coefficient and first variations of a transformed letter. -/

theorem emit_tick (s t : ℂ) (c : Fin 3) (i k : Fin 4) (e : JetExpr) :
    emit s t c (tick i k e) = if k = i then emit s t c e else 0 := by
  unfold tick
  split <;> rfl

theorem linear_tick (c : Fin 3) (i k : Fin 4) (e : JetExpr) :
    linearTerm c (tick i k e) = if k = i then linearTerm c e else 0 := by
  unfold tick
  split <;> rfl

theorem quadratic_tick (c : Fin 3) (i k : Fin 4) (e : JetExpr) :
    quadraticTerm c (tick i k e) = if k = i then quadraticTerm c e else 0 := by
  unfold tick
  split <;> rfl

theorem emit_step (i j k : Fin 4) (c : Fin 3) (e : JetExpr) :
    emit 0 0 c (step i j k e) = total k (emit 0 0 c e) := by
  induction e with
  | leaf x =>
    simp only [step,emit,emit_tick,zero_smul,ite_self,add_zero,total_generator]
    rfl
  | zero => rw [step,emit, map_zero]
  | plus e f a b => rw [step,emit,emit,a,b,map_add]
  | lin e ih => simp only [step,emit,emit_tick,zero_smul,ite_self,add_zero,map_zero]
  | quad e ih => simp only [step,emit,zero_smul,map_zero]

theorem emit_drag (i j : Fin 4) (c : Fin 3) (x : Letter) :
    emit 0 0 c (drag i j x) = FreeAlgebra.ι ℂ (x,c) := by
  cases x with
  | curv ds ρ σ =>
    induction ds with
    | nil => simp [drag,tensor,emit,emit_tick]
    | cons k ds ih =>
      change emit 0 0 c (drag i j ((Letter.curv ds ρ σ).der k)) = _
      rw [drag_der,emit_step,ih,total_generator]
      rfl
  | gluino ds α =>
    induction ds with
    | nil => rfl
    | cons k ds ih =>
      change emit 0 0 c (drag i j ((Letter.gluino ds α).der k)) = _
      rw [drag_der,emit_step,ih,total_generator]
      rfl

/-! First variation commutators on expressions. -/

theorem linear_step (i j k : Fin 4) (c : Fin 3) (e : JetExpr) :
    linearTerm c (step i j k e) =
      total k (linearTerm c e) + if k = i then total j (emit 0 0 c e) else 0 := by
  induction e with
  | leaf x =>
    simp only [step,linearTerm,linear_tick,emit,total_generator,map_zero]
    rfl
  | zero => simp [step,linearTerm,emit]
  | plus e f a b =>
    simp only [step,linearTerm,emit,map_add,a,b]
    split <;> abel
  | lin e ih =>
    simp only [step,linearTerm,linear_tick,emit_step,emit,zero_smul,map_zero,ite_self]
  | quad e ih => simp only [step,linearTerm,emit,zero_smul,map_zero,ite_self,add_zero]

theorem quadratic_step (i j k : Fin 4) (c : Fin 3) (e : JetExpr) :
    quadraticTerm c (step i j k e) =
      total k (quadraticTerm c e) + if k = i then linearTerm c e else 0 := by
  induction e with
  | leaf x => simp only [step,quadraticTerm,quadratic_tick,linearTerm,map_zero]
  | zero => simp [step,quadraticTerm,linearTerm]
  | plus e f a b =>
    simp only [step,quadraticTerm,linearTerm,map_add,a,b]
    split <;> abel
  | lin e ih => simp only [step,quadraticTerm,quadratic_tick,linearTerm,map_zero]
  | quad e ih => simp only [step,quadraticTerm,linearTerm,emit_step,ite_self,add_zero]

theorem linear_der (i j k : Fin 4) (c : Fin 3) (x : Letter) :
    linearTerm c (drag i j (x.der k)) =
      total k (linearTerm c (drag i j x)) +
        if k = i then FreeAlgebra.ι ℂ (x.der j,c) else 0 := by
  rw [drag_der,linear_step,emit_drag,total_generator]
  rfl

theorem quadratic_der (i j k : Fin 4) (c : Fin 3) (x : Letter) :
    quadraticTerm c (drag i j (x.der k)) =
      total k (quadraticTerm c (drag i j x)) +
        if k = i then linearTerm c (drag i j x) else 0 := by
  rw [drag_der,quadratic_step]

end

section
variable {s u : ℝ} {ρ σ : Fin 4}
open JetExpr
variable {e : JetExpr}

/-! Derivatives of the expression at zero displacement. -/

theorem origin_scale {A : Type} [AddCommGroup A] [Module ℂ A] {f : ℝ → A} {x : A}
    (d : Flow (0:ℝ) 1 f x) : Flow (0:ℝ) 1 (fun y => (y:ℂ) • f y) (f 0) := by
  have h := d.scale Complex.ofRealCLM.contDiff
  rw [Complex.ofRealCLM.fderiv,map_zero,zero_smul,add_zero,
    Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] at h
  exact h

theorem linear_flow (c : Fin 3) (e : JetExpr) :
    Flow (0:ℝ) 1 (fun s : ℝ => emit s 0 c e) (linearTerm c e) := by
  induction e with
  | leaf z => exact Flow.const _ _ _
  | zero => exact Flow.const _ _ _
  | plus e f h g => exact h.add g
  | lin e h =>
    have t := origin_scale h
    rw [Complex.ofReal_zero] at t
    exact t
  | quad e h =>
    simp only [emit,zero_smul,linearTerm]
    exact Flow.const _ _ _

theorem quadratic_flow (c : Fin 3) (e : JetExpr) :
    Flow (0:ℝ) 1 (fun u : ℝ => emit 0 u c e) (quadraticTerm c e) := by
  induction e with
  | leaf z => exact Flow.const _ _ _
  | zero => exact Flow.const _ _ _
  | plus e f h g => exact h.add g
  | lin e h =>
    simp only [emit,zero_smul,quadraticTerm]
    exact Flow.const _ _ _
  | quad e h =>
    have t := origin_scale h
    rw [Complex.ofReal_zero] at t
    exact t

end

#print axioms TensorJets.JetExpr
#print axioms TensorJets.tick
#print axioms TensorJets.step
#print axioms TensorJets.tensor
#print axioms TensorJets.drag
#print axioms TensorJets.drag_der
#print axioms TensorJets.emit
#print axioms TensorJets.linearTerm
#print axioms TensorJets.quadraticTerm
#print axioms TensorJets.emit_tick
#print axioms TensorJets.linear_tick
#print axioms TensorJets.quadratic_tick
#print axioms TensorJets.emit_step
#print axioms TensorJets.emit_drag
#print axioms TensorJets.linear_step
#print axioms TensorJets.quadratic_step
#print axioms TensorJets.linear_der
#print axioms TensorJets.quadratic_der
#print axioms TensorJets.origin_scale
#print axioms TensorJets.linear_flow
#print axioms TensorJets.quadratic_flow

end TensorJets
end
