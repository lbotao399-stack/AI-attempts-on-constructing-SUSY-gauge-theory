import ChargeLimit.WardWords

/-! Evaluation intertwines all finite current operations with the
literal article formulas. Nothing has been projected to a sector
or differentiated outside the chosen domain. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.GNS.Ward
open Physical Ordered Realization
variable {T : QuantumTheory} (V : Kinematics T)

lemma current_eval (z y : ℂ) (μ α : Fin 4) (f : Test) (v : Formal) :
    domainEval V (current z y μ α f v) =
      T.supercurrent z y μ α f (domainEval V v) := by
  simp only [current,QuantumTheory.supercurrent,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,prepend_eval]

lemma adjoint_eval (z y : ℂ) (μ α : Fin 4) (f : Test) (v : Formal) :
    domainEval V (currentAdj z y μ α f v) =
      currentStar T z y μ α f (domainEval V v) := by
  simp only [currentAdj,currentStar,reverseField,dagger,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,prepend_eval]

lemma response_eval (w : ℂ) (α : Fin 2) (b : Bool) (f : Test) (v : Formal) :
    domainEval V (response w α b f v) = varied T w α b f (domainEval V v) := by
  cases b <;> simp only [response,varied,Bool.false_eq_true,if_false,if_true,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_sum,map_smul,
    map_zero,prepend_eval]

lemma momentum_eval (k : Fin 4 → ℂ) (l : Paper.Field) (f : Test) (v : Formal) :
    domainEval V (momentum k l f v) = driftField T k l f (domainEval V v) := by
  simp only [momentum,driftField,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    prepend_eval]

lemma equation_eval (z y w : ℂ) (n : ℕ) (f : Test) (s : Slot) (v : Formal) :
    domainEval V (equation z y w n f s v) =
      Moment.operator n f z y w 1 s T (domainEval V v) := by
  cases s <;> simp only [equation,Moment.operator,Moment.rhs,Pi.sub_apply,
    divCurrent,singleAt,bracket,doubleAt,left,right,leftTest,rightTest,twice,δ,
    LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.mul_apply,one_smul,map_sum,map_add,map_sub,map_smul,prepend_eval,
    current_eval,adjoint_eval,response_eval,momentum_eval]

lemma clock_eval (z y : ℂ) (v : Formal) :
    domainEval V (clock z y v) = Moment.total ![z,y,0] T (domainEval V v) := by
  rw [Ward.clock,LinearMap.sum_apply,map_sum,Moment.total,Finset.sum_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro α _
  dsimp only [left,Moment.cell,Moment.tileAdj,Moment.clockCut,leftTest,Pi.add_apply,Pi.mul_apply]
  rw [LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,map_add,
    adjoint_eval,current_eval,current_eval,adjoint_eval]
  rw [show (![z,y,(0:ℂ)] : Fit) 0 = z from rfl,show (![z,y,(0:ℂ)] : Fit) 1 = y from rfl,
    LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply]

theorem vacuum_eval (z y : ℂ) :
    vacuumTest (vacuumNumber V) z y = Cells.trace V z y := by
  have he := Moment.cost_eq V ![z,y,0]
  rw [Moment.cost,Moment.value_eq V] at he
  rw [vacuumTest,read_gram,← pairing,evaluation_ket,← domainEval_val,clock_eval,
    domainEval_ket]
  have h0 : vec V [] = vacuum V := rfl
  rw [h0]
  change (⟪T.vacuum,(Moment.total ![z,y,0] T (vacuum V):T.H)⟫_ℂ).re = _
  exact he

end ChargeLimit.GNS.Ward
