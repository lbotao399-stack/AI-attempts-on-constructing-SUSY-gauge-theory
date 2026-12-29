import XuGap.ActualStationaryCurvedGramInverse948
import XuGap.ActualStationaryCurvedGramError948

/-! Actual original Curvature (4)-(6) same literal Z, V(Z0) and
V(Z0^-1). The physical error bounds enter only on their original
two sources, not as an independently supplied residual or Q0.
Retain the true curved inverse as constant member of the actual
stationary generated roster. -/
noncomputable section
namespace XuGap.ActualStationaryCurvedQ0Source948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryInverseRoster948
variable {I M:Type} [Fintype I] [DecidableEq I]

theorem actual_original_q0 (d:I→I→ℝ) (ρ:I→M→ℝ) (a b:ℝ) (ha:0≤a) (hba:b<a)
    (hd:∀ i j,0≤d i j) (h0:∀ i,d i i=0) (ht:∀ i j k,d i k≤d i j+d j k)
    (Z VZ VQ:Matrix I I ℂ) (L δ CA CB CD:ℝ)
    (hL:1≤L) (hδ:0≤δ) (hCA:0≤CA) (hCB:0≤CB) (hCD:0≤CD)
    (hSmall:(CD+CA*CB)*δ*L^68≤1/2)
    (hZ:bound (pure d a) (Z-VZ) (CA*δ*L^54))
    (hQ:bound (pure d a) VQ (CB*L^14))
    (hP:bound (pure d a) (1-VZ*VQ) (CD*δ*L^32)):
    let Q0:=curvedInverse Z VQ
    Z*Q0=1 ∧ Q0*Z=1 ∧ bound (pure d a) Q0 (2*CB*L^14) ∧
    bound (pure d a) (Q0-VQ) (2*CB*(CD+CA*CB)*δ*L^82) ∧
    budget (constant (M:=M) Q0) d ρ b ((1+(a-b)⁻¹)*(2*CB*L^14)) := by
  let q:=(CD+CA*CB)*δ*L^68
  let C:=CB*L^14
  have hLp:0≤L:=by linarith
  have hq:0≤q:=by unfold q; positivity
  have hC:0≤C:=by unfold C; positivity
  have hq1:q<1:=by unfold q; linarith
  obtain ⟨hw,_,hsub⟩:=pure_geometry d a ha hd h0 ht
  have hE:=literal_original_error (pure d a) (fun i j=>by linarith [hw i j]) hsub Z VZ VQ L δ CA CB CD
    hL hδ hCA hCB hCD hZ hQ hP
  obtain ⟨hR,hL',hB,hD,_⟩:=actual_curved_inverse d a b ha hba hd h0 ht Z VQ q C hq hq1 hC hQ hE
  have hden:0<1-q:=by linarith
  have h2:C/(1-q)≤2*C:=by
    apply (div_le_iff₀ hden).mpr
    have hq2:q≤1/2:=hSmall
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hq2)]
  have hD2:C*q/(1-q)≤2*C*q:=by
    rw [mul_div_assoc,show C*(q/(1-q))=q*(C/(1-q)) by ring]
    exact (mul_le_mul_of_nonneg_left h2 hq).trans_eq (by ring)
  have hB':bound (pure d a) (curvedInverse Z VQ) (2*CB*L^14):=
    bound_mono _ _ _ _ hB (h2.trans_eq (by unfold C; ring))
  have hD':bound (pure d a) (curvedInverse Z VQ-VQ) (2*CB*(CD+CA*CB)*δ*L^82):=
    bound_mono _ _ _ _ hD (hD2.trans_eq (by unfold C q; ring))
  have hBudget:=XuGap.ActualStationaryWeightedGramReserve948.actual_rooted_budget d hd a b _ hba _ hB'
  exact ⟨hR,hL',hB',hD',XuGap.ActualStationaryCompleteInverseBudget948.constant_budget _ _ _ _ _ hBudget.1 hBudget.2⟩

end XuGap.ActualStationaryCurvedQ0Source948
end
#print axioms XuGap.ActualStationaryCurvedQ0Source948.actual_original_q0
