import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Step17Source.Occupied.Marked
noncomputable section
/-- Actual fixed local read count is a scalar before period. With the
same physical weak chord and held coordinate O(t), the two original
sine errors, rooted sine insertion and DQ-discrepancy price are O(t²).
The gauge-return factor three is included only once. -/
theorem actualOldNativeAnnularNoiseSineActualScale432
    (K t α W B Cδ Cw Cd Cn M:ℝ)
    (hK:0≤K)(ht:0≤t)(hα:0≤α)(hW:0≤W)(hB:0≤B)
    (hδ:0≤Cδ)(hw:0≤Cw)(hd:0≤Cd)(hn:0≤Cn)(hM:0≤M)
    (hα':α≤Cδ*t)(hW':W≤Cw*t)(hB':B≤Cn*t):
    3*((875*K^2+38*K)*α^2+(875*K^2+38*K)*(α+2*B)^2+
       5*K*(W^2+2*W*α)+M*B*(Cd*α))≤
      3*((875*K^2+38*K)*Cδ^2+(875*K^2+38*K)*(Cδ+2*Cn)^2+
       5*K*(Cw^2+2*Cw*Cδ)+M*Cn*Cd*Cδ)*t^2:=by
  have ha0:α^2≤(Cδ*t)^2:=(sq_le_sq₀ hα (by positivity)).2 hα'
  have ha1:(α+2*B)^2≤((Cδ+2*Cn)*t)^2:=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).2
    nlinarith only [hα',hB']
  have hw0:W^2≤(Cw*t)^2:=(sq_le_sq₀ hW (by positivity)).2 hW'
  have hw1:W*α≤(Cw*t)*(Cδ*t):=mul_le_mul hW' hα' hα (by positivity)
  have hd0:B*(Cd*α)≤(Cn*t)*(Cd*(Cδ*t)):=
    mul_le_mul hB' (mul_le_mul_of_nonneg_left hα' hd) (by positivity) (by positivity)
  have hc:0≤875*K^2+38*K:=by positivity
  have h0:=mul_le_mul_of_nonneg_left ha0 hc
  have h1:=mul_le_mul_of_nonneg_left ha1 hc
  have h2:=mul_le_mul_of_nonneg_left (show W^2+2*W*α≤(Cw*t)^2+2*((Cw*t)*(Cδ*t)) by linarith only [hw0,hw1]) (show 0≤5*K by positivity)
  have h3:=mul_le_mul_of_nonneg_left hd0 hM
  calc
    _≤3*((875*K^2+38*K)*(Cδ*t)^2+(875*K^2+38*K)*((Cδ+2*Cn)*t)^2+
       5*K*((Cw*t)^2+2*((Cw*t)*(Cδ*t)))+M*((Cn*t)*(Cd*(Cδ*t)))):=by
      nlinarith only [h0,h1,h2,h3]
    _=_:=by ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularNoiseSineActualScale432
