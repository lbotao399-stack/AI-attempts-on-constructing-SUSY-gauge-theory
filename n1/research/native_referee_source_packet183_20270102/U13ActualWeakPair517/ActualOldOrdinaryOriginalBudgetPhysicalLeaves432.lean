import ActualOldOrdinaryOriginalBudgetThreshold432
import ActualOldOrdinaryOriginalBandEnvelope432
noncomputable section
namespace Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432
open scoped ENNReal
set_option maxHeartbeats 500000

def stageColumn (L m:ℕ)(a T:ℝ):ActualOldOrdinaryOriginalBudget432 :=
  ⟨ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*Real.exp ((2*(2*a))*(4*(m:ℝ)*L))),
    ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*(4*((12*m*L:ℕ):ℝ)^2*T)*Real.exp (a*(8*(m:ℝ)*L)))⟩
theorem stageColumnLinear (L m:ℕ)(a ε:ℝ):
    Linear (stageColumn L m a ε) (stageColumn L m a 1) (ENNReal.ofReal ε):=by
  refine ⟨le_rfl,?_⟩
  dsimp [stageColumn]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

def stageBand (B σ K d T η kd kt:ℝ):ActualOldOrdinaryOriginalBudget432 :=
  let S:=ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
  let A0:=12*ENNReal.ofReal B*S
  let E0:=12*ENNReal.ofReal (8*K*η*B^2)*S^2
  let D0:=ENNReal.ofReal (12*B*(kd*d+kt*T))*S
  ⟨ENNReal.ofReal ‖(1/2:ℂ)‖*(1+2*A0),
   ENNReal.ofReal ‖(1/2:ℂ)‖*(D0+A0*(2*E0))⟩

theorem stageBandLinear (B σ K d ε kd kt:ℝ)
    (hB:0≤B)(hK:0≤K)(hkd:0≤kd)(hkt:0≤kt)(hd:d≤ε):
    Linear (stageBand B σ K d ε ε kd kt) (stageBand B σ K 1 1 1 kd kt) (ENNReal.ofReal ε):=by
  refine ⟨le_rfl,?_⟩
  let S:=ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
  let A0:=12*ENNReal.ofReal B*S
  let Dδ:=ENNReal.ofReal (12*B*(kd*d+kt*ε))*S
  let D1:=ENNReal.ofReal (12*B*(kd+kt))*S
  let Eε:=12*ENNReal.ofReal (8*K*ε*B^2)*S^2
  let E1:=12*ENNReal.ofReal (8*K*B^2)*S^2
  let half:=ENNReal.ofReal ‖(1/2:ℂ)‖
  have hlinR:12*B*(kd*d+kt*ε)≤(12*B*(kd+kt))*ε:=by
    calc
      _≤12*B*(kd*ε+kt*ε):=mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hd hkd) le_rfl) (by positivity)
      _=_:=by ring
  have hD:Dδ≤D1*ENNReal.ofReal ε:=by
    calc
      _≤ENNReal.ofReal ((12*B*(kd+kt))*ε)*S:=mul_le_mul_right' (ENNReal.ofReal_le_ofReal hlinR) _
      _=_:=by rw [ENNReal.ofReal_mul (by positivity)];dsimp [D1];ac_rfl
  have hEeq:ENNReal.ofReal (8*K*ε*B^2)=ENNReal.ofReal (8*K*B^2)*ENNReal.ofReal ε:=by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1;ring
  have hE:Eε=E1*ENNReal.ofReal ε:=by dsimp [Eε,E1];rw [hEeq];ac_rfl
  change half*(Dδ+A0*(2*Eε))≤half*((ENNReal.ofReal (12*B*(kd*1+kt*1))*S)+
      A0*(2*(12*ENNReal.ofReal (8*K*1*B^2)*S^2)))*ENNReal.ofReal ε
  simp only [mul_one]
  change half*(Dδ+A0*(2*Eε))≤half*(D1+A0*(2*E1))*ENNReal.ofReal ε
  calc
    _≤half*(D1*ENNReal.ofReal ε+A0*(2*(E1*ENNReal.ofReal ε))):=
      mul_le_mul_left' (add_le_add hD (by rw [hE])) _
    _=_:=by simp only [add_mul,mul_add];ac_rfl

theorem stageColumnFinite (L m:ℕ)(a T:ℝ):Finite (stageColumn L m a T):=by
  dsimp [Finite,stageColumn];constructor <;> finiteness
theorem stageBandFinite (B σ K d T η kd kt:ℝ):Finite (stageBand B σ K d T η kd kt):=by
  dsimp [Finite,stageBand];constructor <;> finiteness
end Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.stageColumnLinear
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.stageBandLinear
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.stageColumnFinite
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.stageBandFinite
