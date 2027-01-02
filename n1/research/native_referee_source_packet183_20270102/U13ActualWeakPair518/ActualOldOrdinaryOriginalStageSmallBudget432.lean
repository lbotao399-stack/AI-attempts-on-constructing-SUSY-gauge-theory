import ActualOldOrdinaryOriginalBudgetPhysicalLeaves432
noncomputable section
namespace Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432
open scoped ENNReal
set_option maxHeartbeats 500000

theorem stageStatLinear (p e:ℝ≥0∞)(ε:ℝ)(hε:ε≤1):
    Linear (stat p e (ENNReal.ofReal ε)) (stat p e 1) (ENNReal.ofReal ε) :=by
  have he:ENNReal.ofReal ε≤(1:ℝ≥0∞):=by simpa using ENNReal.ofReal_le_ofReal hε
  refine ⟨?_,?_⟩
  · unfold stat
    exact add_le_add le_rfl (mul_le_mul' (mul_le_mul_left' he (1+p)) le_rfl)
  · dsimp [stat];simp only [mul_one];apply le_of_eq;ac_rfl

theorem stageStatFinite (p e g:ℝ≥0∞)(hp:p≠∞)(hg:g≠∞):Finite (stat p e g):=by
  dsimp [Finite,stat];constructor <;> finiteness

def stageCorrector (L:ℕ)(Acap:ℝ):ActualOldOrdinaryOriginalBudget432 :=
  ⟨ENNReal.ofReal (Acap*(L:ℝ)^14),0⟩

theorem stageCorrectorLinear (L:ℕ)(Acap ε:ℝ):
    Linear (stageCorrector L Acap) (stageCorrector L Acap) (ENNReal.ofReal ε):=by simp [Linear,stageCorrector]

theorem stageCorrectorFinite (L:ℕ)(Acap:ℝ):Finite (stageCorrector L Acap):=by
  simp [Finite,stageCorrector]

theorem stageStokesSlope (a ε:ℝ):
    ENNReal.ofReal (4*ε*(6/a)^2)=ENNReal.ofReal (4*(6/a)^2)*ENNReal.ofReal ε:=by
  rw [←ENNReal.ofReal_mul (by positivity)];congr 1;ring

theorem actualStageProductLinear432 (L m:ℕ)(a B σ K d ε Acap:ℝ)(z:ℂ)
    (hB:0≤B)(hK:0≤K)(hd:d≤ε)(hε:ε≤1)(hz:‖z‖≤ε):
    let S:=stageColumn L m a ε
    let P:=stageBand B σ K ε ε ε 2 36
    let H:=stageBand B σ K d ε ε (4*(L:ℝ)) (36*(L:ℝ)^2)
    let A:=stageCorrector L Acap
    let Bstat:=stat P.raw P.group (ENNReal.ofReal ε)
    let S0:=stageColumn L m a 1
    let P0:=stageBand B σ K 1 1 1 2 36
    let H0:=stageBand B σ K 1 1 1 (4*(L:ℝ)) (36*(L:ℝ)^2)
    let B0:=stat P0.raw P0.group 1
    Linear (product a ε S P Bstat H A z 0)
      (productLinear (ENNReal.ofReal (4*(6/a)^2)) S0 P0 B0 H0 A 0) (ENNReal.ofReal ε):=by
  intro S P H A Bstat S0 P0 H0 B0
  have hp:Linear P P0 (ENNReal.ofReal ε):=stageBandLinear B σ K ε ε 2 36 hB hK (by norm_num) (by norm_num) le_rfl
  have he : Linear Bstat B0 (ENNReal.ofReal ε):=by
    change Linear (stat P.raw P.group (ENNReal.ofReal ε)) (stat P0.raw P0.group 1) _
    have hraw:P.raw=P0.raw:=rfl
    rw [hraw]
    exact stageStatLinear _ _ _ hε
  exact linearProduct a ε z 0 (ENNReal.ofReal ε) _ S P Bstat H A S0 P0 B0 H0 A
    (stageStokesSlope a ε).le (ENNReal.ofReal_le_ofReal hz)
    (stageColumnLinear L m a ε) hp he
    (stageBandLinear B σ K d ε (4*(L:ℝ)) (36*(L:ℝ)^2) hB hK (by positivity) (by positivity) hd)
    (stageCorrectorLinear L Acap ε)

theorem actualStageThreshold432 (L m:ℕ)(a B σ K Acap:ℝ):
    let S0:=stageColumn L m a 1
    let P0:=stageBand B σ K 1 1 1 2 36
    let H0:=stageBand B σ K 1 1 1 (4*(L:ℝ)) (36*(L:ℝ)^2)
    let B0:=stat P0.raw P0.group 1
    let A:=stageCorrector L Acap
    ∃ε:ℝ,0<ε ∧ ε≤1 ∧
      (productLinear (ENNReal.ofReal (4*(6/a)^2)) S0 P0 B0 H0 A 0).group*ENNReal.ofReal ε≤(2:ℝ≥0∞)⁻¹:=by
  intro S0 P0 H0 B0 A
  have hP:Finite P0:=stageBandFinite _ _ _ _ _ _ _ _
  have hB:Finite B0:=stageStatFinite _ _ _ hP.1 (by simp)
  exact finiteProductHalf _ S0 P0 B0 H0 A 0 ENNReal.ofReal_ne_top (stageColumnFinite _ _ _ _) hP hB
    (stageBandFinite _ _ _ _ _ _ _ _) (stageCorrectorFinite _ _)

end Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.actualStageProductLinear432
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.actualStageThreshold432
