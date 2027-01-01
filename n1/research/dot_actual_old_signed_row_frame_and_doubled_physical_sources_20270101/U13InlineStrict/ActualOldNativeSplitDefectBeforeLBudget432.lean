import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Exact positive budget arithmetic for the actual separated
fine/noise/complement local Gram. Bare physical row/column
mixed scales cancel; genuine weak route length L remains. -/
noncomputable section
namespace Step17Source.Occupied.Marked

theorem actualOldNativeSplitDefectBeforeLBudget432
    (η Kf Kn Kc G H L δ r:ℝ)
    (hη:0<η)(hKf:0≤Kf)(hKn:0≤Kn)(hKc:0≤Kc)(hG:0≤G)(hH:0≤H)
    (hL:1≤L)(hδ:0≤δ):
    let Df:=2*(Kf/L^2)*(δ*(2*L/η+2*L)+Real.exp (-(η/2)*(L*r-2*L)/L))*H
    let Dn:=2*Kn*(δ*(2/η)+Real.exp (-(η/2)*r))*H
    let Dk:=2*Kc*(δ*(2/η)+Real.exp (-(η/2)*r))*H
    let D:=(36*Kf*L^2*G)*(36*Df)+(36*L^4*Df)*(36*(Kf/L^2)*G)+
      ((12*Kn*G)*(36*Dn)+(12*Dn)*(36*Kn*G))+
      ((48*Kc*G)*(36*Dk)+(48*Dk)*(36*Kc*G))
    let A:=G*H*(5184*Kf^2+1728*Kn^2+6912*Kc^2)*(2/η+2)
    let B:=G*H*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Kc^2)
    D≤A*δ*L+B*Real.exp (-(η/2)*r):=by
  dsimp only
  have hL0:0<L:=lt_of_lt_of_le (by norm_num) hL
  have he:Real.exp (-(η/2)*(L*r-2*L)/L)=Real.exp η*Real.exp (-(η/2)*r):=by
    rw [←Real.exp_add]
    congr 1
    field_simp [hL0.ne'] <;> ring
  rw [he]
  have he2:2/η+2≥0:=by positivity
  have hδL:δ≤δ*L:=by nlinarith
  have hD:δ*(2/η)≤δ*L*(2/η+2):=by
    calc
      _≤δ*(2/η+2):=mul_le_mul_of_nonneg_left (by linarith) hδ
      _≤_:=mul_le_mul_of_nonneg_right hδL he2
  have hmixed:
      (36*Kf*L^2*G)*(36*(2*(Kf/L^2)*(δ*(2*L/η+2*L)+Real.exp η*Real.exp (-(η/2)*r))*H))+
      (36*L^4*(2*(Kf/L^2)*(δ*(2*L/η+2*L)+Real.exp η*Real.exp (-(η/2)*r))*H))*(36*(Kf/L^2)*G)
      =G*H*(5184*Kf^2)*(δ*L*(2/η+2)+Real.exp η*Real.exp (-(η/2)*r)):=by
    field_simp [hL0.ne',hη.ne'] <;> ring
  rw [hmixed]
  have hnoise:
      (12*Kn*G)*(36*(2*Kn*(δ*(2/η)+Real.exp (-(η/2)*r))*H))+
      (12*(2*Kn*(δ*(2/η)+Real.exp (-(η/2)*r))*H))*(36*Kn*G)
      =G*H*(1728*Kn^2)*(δ*(2/η)+Real.exp (-(η/2)*r)):=by ring
  have hcomp:
      (48*Kc*G)*(36*(2*Kc*(δ*(2/η)+Real.exp (-(η/2)*r))*H))+
      (48*(2*Kc*(δ*(2/η)+Real.exp (-(η/2)*r))*H))*(36*Kc*G)
      =G*H*(6912*Kc^2)*(δ*(2/η)+Real.exp (-(η/2)*r)):=by ring
  rw [hnoise,hcomp]
  calc
    _≤G*H*(5184*Kf^2)*(δ*L*(2/η+2)+Real.exp η*Real.exp (-(η/2)*r))+
      (G*H*(1728*Kn^2)*(δ*L*(2/η+2)+Real.exp (-(η/2)*r))+
      G*H*(6912*Kc^2)*(δ*L*(2/η+2)+Real.exp (-(η/2)*r))):=by
        have hN:=mul_le_mul_of_nonneg_left (add_le_add hD (le_rfl (a:=Real.exp (-(η/2)*r))))
          (show 0≤G*H*(1728*Kn^2) by positivity)
        have hK:=mul_le_mul_of_nonneg_left (add_le_add hD (le_rfl (a:=Real.exp (-(η/2)*r))))
          (show 0≤G*H*(6912*Kc^2) by positivity)
        linarith only [hN,hK]
    _=_:=by ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSplitDefectBeforeLBudget432
