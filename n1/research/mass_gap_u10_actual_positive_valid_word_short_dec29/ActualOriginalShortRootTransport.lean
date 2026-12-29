import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace XuGap
/-- Original local root transport of good-path curvature. Q and
its true unitary inverse have norm at most one, both near identity
by the same actual ordered path bound. No arbitrary gauge choice. -/
theorem actualShortRootTransport {R:Type} [NormedRing R]
    (Q Qi L lin:R) (u v:ℝ) (hu:0≤u) (hu8:u≤1/8) (hv:0≤v)
    (hQi:‖Qi‖≤1) (hQ:‖Q-1‖≤2*v) (hQid:‖Qi-1‖≤2*v)
    (hLin:‖lin‖≤u) (hL:‖L-lin‖≤4*u^2):
    ‖Q*L*Qi-lin‖≤4*u^2+6*v*u:=by
  have hLn:‖L‖≤(3/2:ℝ)*u:=by
    have ht:‖L‖≤‖L-lin‖+‖lin‖:=by
      calc
        ‖L‖=‖(L-lin)+lin‖:=by rw [sub_add_cancel]
        _≤‖L-lin‖+‖lin‖:=norm_add_le _ _
    have hp:=mul_le_mul_of_nonneg_left hu8 hu
    nlinarith
  rw [show Q*L*Qi-lin=(Q-1)*L*Qi+L*(Qi-1)+(L-lin) by noncomm_ring]
  have h1:‖(Q-1)*L*Qi‖≤3*v*u:=by
    calc
      _≤‖(Q-1)*L‖*‖Qi‖:=norm_mul_le _ _
      _≤(‖Q-1‖*‖L‖)*‖Qi‖:=mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _≤((2*v)*((3/2:ℝ)*u))*1:=mul_le_mul (mul_le_mul hQ hLn (norm_nonneg _) (mul_nonneg (by norm_num) hv)) hQi (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hv) (mul_nonneg (by norm_num) hu))
      _=3*v*u:=by ring
  have h2:‖L*(Qi-1)‖≤3*v*u:=by
    calc
      _≤‖L‖*‖Qi-1‖:=norm_mul_le _ _
      _≤((3/2:ℝ)*u)*(2*v):=mul_le_mul hLn hQid (norm_nonneg _) (mul_nonneg (by norm_num) hu)
      _=3*v*u:=by ring
  have h:= (norm_add_le ((Q-1)*L*Qi+L*(Qi-1)) (L-lin)).trans
    (add_le_add_right (norm_add_le ((Q-1)*L*Qi) (L*(Qi-1))) _)
  linarith
#print axioms actualShortRootTransport
end XuGap
