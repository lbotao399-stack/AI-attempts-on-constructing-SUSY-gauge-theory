import TargetThinAnnihilator.Defect

/-! Uniform size bound for the exact periodic support, also valid when different integer representatives coincide on a small torus. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
def offsetCode (r : ℕ) (x : Lattice N) (i : {j // j ∈ (ball r x).toFinset}) :
    (Fin 4 → Fin (2*r + 1)) × Fin 4 × Fin 3 :=
  (fun μ => ⟨((((i.val.1-x) μ).valMinAbs + (r:ℤ))).toNat, by
    have hd := (coord_le i.val.1 x μ).trans (mem_ball.mp (List.mem_toFinset.mp i.property))
    omega⟩, i.val.2)

theorem offset_injective (r : ℕ) (x : Lattice N) : Function.Injective (offsetCode r x) := by
  intro i j he
  apply Subtype.ext
  have hspin := congrArg Prod.snd he
  refine Prod.ext ?_ hspin
  have ha := congrArg Prod.fst he
  funext μ
  have hb := congrArg Fin.val (congrFun ha μ)
  simp only [offsetCode] at hb
  have hi := (coord_le i.val.1 x μ).trans (mem_ball.mp (List.mem_toFinset.mp i.property))
  have hj := (coord_le j.val.1 x μ).trans (mem_ball.mp (List.mem_toFinset.mp j.property))
  have hc : ((i.val.1-x) μ).valMinAbs = ((j.val.1-x) μ).valMinAbs := by omega
  have he' := congrArg (fun z : ℤ => (z : ZMod N.val)) hc
  simpa only [ZMod.coe_valMinAbs, Pi.sub_apply, sub_left_inj] using he'

theorem ball_card (r : ℕ) (x : Lattice N) :
    (ball r x).toFinset.card ≤ 12 * (2*r+1)^4 := by
  have h := Fintype.card_le_of_injective (offsetCode r x) (offset_injective r x)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    show (4:ℕ)*3 = 12 from rfl, Nat.mul_comm 12] using h

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.offsetCode
#print axioms TargetThinAnnihilator.offset_injective
#print axioms TargetThinAnnihilator.ball_card
