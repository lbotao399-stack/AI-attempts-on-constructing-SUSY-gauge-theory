import XuGap.ActualStationaryWeightedGramNeumann948
import XuGap.ActualStationaryWeightedGramReserve948
import XuGap.ActualStationaryCompleteInverseBudget948

/-! Actual original curved Gram (Curvature (4)-(6)). Q is the
covariantized FREE inverse, Z is the literal curved Gram. The
residual is definitionally 1−Z Q; the same two-sided curved inverse
is used as the order-zero inverse roster. Pure exponential Neumann
first, then spend reserve for complete rooted coefficient budget. -/
noncomputable section
namespace XuGap.ActualStationaryCurvedGramInverse948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryWeightedGramSeries948
open XuGap.ActualStationaryWeightedGramNeumann948
open XuGap.ActualStationaryWeightedGramReserve948
open XuGap.ActualStationaryCompleteInverseBudget948
open XuGap.NativeStationaryInheritanceWeight947
variable {I:Type} [Fintype I] [DecidableEq I]

def curvedInverse (Z Q:Matrix I I ℂ):Matrix I I ℂ:=Q*series (1-Z*Q)

def pure (d:I→I→ℝ) (a:ℝ) : I→I→ℝ := fun i j=>Real.exp (a*d i j)

omit [Fintype I] [DecidableEq I] in
theorem pure_geometry (d:I→I→ℝ) (a:ℝ) (ha:0≤a) (hd:∀ i j,0≤d i j)
    (h0:∀ i,d i i=0) (ht:∀ i j k,d i k≤d i j+d j k):
    (∀ i j,1≤pure d a i j)∧(∀ i,pure d a i i=1)∧
    (∀ i j k,pure d a i k≤pure d a i j*pure d a j k) := by
  refine ⟨fun i j=>Real.one_le_exp_iff.mpr (mul_nonneg ha (hd i j)),?_,?_⟩
  · intro i
    simp [pure,h0]
  · intro i j k
    unfold pure
    rw [←Real.exp_add,←mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht i j k) ha)

theorem actual_curved_inverse (d:I→I→ℝ) (a b:ℝ) (ha:0≤a) (hba:b<a)
    (hd:∀ i j,0≤d i j) (h0:∀ i,d i i=0) (ht:∀ i j k,d i k≤d i j+d j k)
    (Z Q:Matrix I I ℂ) (q C:ℝ) (hq:0≤q) (hq1:q<1) (hC:0≤C)
    (hQ:bound (pure d a) Q C) (hE:bound (pure d a) (1-Z*Q) q):
    Z*curvedInverse Z Q=1 ∧ curvedInverse Z Q*Z=1 ∧
    bound (pure d a) (curvedInverse Z Q) (C/(1-q)) ∧
    bound (pure d a) (curvedInverse Z Q-Q) (C*q/(1-q)) ∧
    bound (fun i j=>rootedWeight b (d i j)) (curvedInverse Z Q) ((1+(a-b)⁻¹)*(C/(1-q))) := by
  obtain ⟨hw,hdiag,hsub⟩:=pure_geometry d a ha hd h0 ht
  have he:Z*Q=1-(1-Z*Q):=by abel
  obtain ⟨hR,hL,hB,hD⟩:=actual_resolvent_correction (pure d a) hw hdiag hsub Z Q (1-Z*Q) q C hq hq1 hC he hQ hE
  exact ⟨hR,hL,hB,hD,actual_rooted_budget d hd a b _ hba _ hB⟩

open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryInverseRoster948
open XuGap.ActualStationaryCompleteFamilyBudget948
theorem actual_curved_constant_budget {M:Type} (d:I→I→ℝ) (ρ:I→M→ℝ)
    (a b:ℝ) (ha:0≤a) (hba:b<a)
    (hd:∀ i j,0≤d i j) (h0:∀ i,d i i=0) (ht:∀ i j k,d i k≤d i j+d j k)
    (Z Q:Matrix I I ℂ) (q C:ℝ) (hq:0≤q) (hq1:q<1) (hC:0≤C)
    (hQ:bound (pure d a) Q C) (hE:bound (pure d a) (1-Z*Q) q):
    let Q0:=curvedInverse Z Q
    Z*Q0=1 ∧ Q0*Z=1 ∧ budget (constant (M:=M) Q0) d ρ b ((1+(a-b)⁻¹)*(C/(1-q))) := by
  obtain ⟨hRight,hLeft,_,_,hBudget⟩:=actual_curved_inverse d a b ha hba hd h0 ht Z Q q C hq hq1 hC hQ hE
  exact ⟨hRight,hLeft,constant_budget _ _ _ _ _ hBudget.1 hBudget.2⟩

end XuGap.ActualStationaryCurvedGramInverse948
end
#print axioms XuGap.ActualStationaryCurvedGramInverse948.pure_geometry
#print axioms XuGap.ActualStationaryCurvedGramInverse948.actual_curved_inverse

#print axioms XuGap.ActualStationaryCurvedGramInverse948.actual_curved_constant_budget
