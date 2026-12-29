import XuGap.ActualStationaryCoverGenericDefect948
import XuGap.ActualStationaryCoverProduct948

/-! Abstract exact transport CONCAT followed by the same weighted
true-displacement square-defect budget. Actual native QColor
and physicalOrderTransport instantiate these named arguments. -/
noncomputable section
namespace XuGap.ActualStationaryCoverTransportDefect948
open XuGap.ActualStationaryCoverGenericGroup948
open XuGap.ActualStationaryCoverGenericDefect948
variable {I L A:Type*} [AddCommGroup L] [NormedRing A]

def transportTerm (shift:I→L→I) (K:L→A) (T:I→L→A) (x:I) (p:L×L):A:=
  K p.1*K p.2*(T x p.1*T (shift x p.1) p.2-T x (p.1+p.2))

theorem transport_defect_bound (w len:L→ℝ) (hw:∀r,1≤w r)
    (hwadd:∀r s,w (r+s)≤w r*w s)
    (shift:I→L→I) (K:L→A) (T:I→L→A)
    (δ M0 M2:ℝ) (hδ:0≤δ) (hM0:0≤M0)
    (h0:Summable (fun r=>w r*‖K r‖))
    (h2:Summable (fun r=>w r*‖K r‖*(len r)^2))
    (hb0:(∑'r,w r*‖K r‖)≤M0)
    (hb2:(∑'r,w r*‖K r‖*(len r)^2)≤M2)
    (hT:∀x r s,‖T x r*T (shift x r) s-T x (r+s)‖≤2*δ*(len r+len s)^2)
    (x:I):
    Summable (fun d=>w d*‖grouped (transportTerm shift K T x) d‖) ∧
      (∑'d,w d*‖grouped (transportTerm shift K T x) d‖)≤8*δ*M2*M0:=by
  let α(r:L):ℝ:=w r*‖K r‖
  have hα(r:L):0≤α r:=mul_nonneg (zero_le_one.trans (hw _)) (norm_nonneg _)
  apply moment_group w len α hw hα h0 h2 δ M0 M2 hδ hM0 hb0 hb2
  intro p
  rcases p with ⟨r,s⟩
  let F:=T x r*T (shift x r) s-T x (r+s)
  have hN:‖K r*K s*F‖≤‖K r‖*‖K s‖*(2*δ*(len r+len s)^2):=
    (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (hT x r s)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  calc
    _≤(w r*w s)*(‖K r‖*‖K s‖*(2*δ*(len r+len s)^2)):=
      mul_le_mul (hwadd r s) hN (norm_nonneg _) (mul_nonneg (zero_le_one.trans (hw _)) (zero_le_one.trans (hw _)))
    _=_:=by unfold α;ring

end XuGap.ActualStationaryCoverTransportDefect948
end
#print axioms XuGap.ActualStationaryCoverTransportDefect948.transport_defect_bound
