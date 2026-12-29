import FluxAlgebra

/-!
# Reconstructing the two Weyl charges from first insertion matrices
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {v : W →ₗ[ℂ] D} {A B : W →ₗ[ℂ] H}

variable (R : FluxReadings g e v) (h : wordGraph s v)

omit [CompleteSpace H] in
theorem move_ops (X : Ops D) (x y : D) :
    ⟪x,X.act y⟫_ℂ = ⟪X.dagger.act x,y⟫_ℂ := by
  rw [X.dagger.pair,X.involution]

def momentumOp (g : Generators m) (i j : Fin 2) : Ops D :=
  if i = j then
    if i = 0 then g.π 0 + g.π 3 else g.π 0 - g.π 3
  else
    if i = 0 then g.π 1 - Complex.I • g.π 2 else g.π 1 + Complex.I • g.π 2

theorem momentum_act (g : Generators m) (i j : Fin 2) :
    (momentumOp g i j).act = bispinor (fun k => (g.π k).act) i j := by
  unfold momentumOp bispinor
  split_ifs <;> rfl

theorem measured_same (i j : Fin 2) :
    measuredQ R h i * measuredQ R h j + measuredQ R h j * measuredQ R h i = 0 := by
  apply ops_word h
  intro u w
  change ⟪v u,(measuredQ R h i).act ((measuredQ R h j).act (v w)) +
    (measuredQ R h j).act ((measuredQ R h i).act (v w))⟫_ℂ = ⟪v u,(0:D)⟫_ℂ
  rw [inner_add_right,move_ops (measuredQ R h i),move_ops (measuredQ R h j) (v u),inner_zero_right]
  change ⟪((measuredQ R h i).dagger.act (v u):H),((measuredQ R h j).act (v w):H)⟫_ℂ +
    ⟪((measuredQ R h j).dagger.act (v u):H),((measuredQ R h i).act (v w):H)⟫_ℂ = 0
  rw [measured_action,measured_action,measured_reflection,measured_reflection,R.same]

theorem measured_mixed (i j : Fin 2) :
    measuredQ R h i * (measuredQ R h j).dagger +
    (measuredQ R h j).dagger * measuredQ R h i = (2 : ℂ) • momentumOp g i j := by
  apply ops_word h
  intro u w
  change ⟪v u,(measuredQ R h i).act ((measuredQ R h j).dagger.act (v w)) +
    (measuredQ R h j).dagger.act ((measuredQ R h i).act (v w))⟫_ℂ =
    ⟪v u,(2 : ℂ) • (momentumOp g i j).act (v w)⟫_ℂ
  rw [inner_add_right,move_ops (measuredQ R h i),move_ops (measuredQ R h j).dagger (v u),
    Ops.involution,momentum_act]
  change ⟪((measuredQ R h i).dagger.act (v u):H),((measuredQ R h j).dagger.act (v w):H)⟫_ℂ +
    ⟪((measuredQ R h j).act (v u):H),((measuredQ R h i).act (v w):H)⟫_ℂ = _
  rw [measured_action,measured_action,measured_reflection,measured_reflection,R.mixed]

def wordCharges : Charges g e where
  Q := measuredQ R h
  odd := measured_odd R h
  mixed i j := by
    rw [← momentum_act g i j]
    exact congrArg Ops.act (measured_mixed R h i j)
  qq := measured_same R h
  comm := measured_commutes R h

theorem wordCharges_unique (p : Charges g e)
    (k : ∀ i u w, ⟪v u,(p.Q i).act (v w)⟫_ℂ = ⟪(v u:H),R.Q i w⟫_ℂ) :
    p = wordCharges R h := by
  have a : p.Q = (wordCharges R h).Q := by
    funext i
    apply ops_word h
    intro u w
    rw [k,← measured_action R h]
    rfl
  suffices t : ∀ r : Charges g e, p.Q = r.Q → p = r from t _ a
  intro r k₁
  cases p
  cases r
  congr

#print axioms XuGap.EnergyUnits.move_ops
#print axioms XuGap.EnergyUnits.momentum_act
#print axioms XuGap.EnergyUnits.measured_same
#print axioms XuGap.EnergyUnits.measured_mixed
#print axioms XuGap.EnergyUnits.wordCharges_unique

end EnergyUnits
end XuGap
