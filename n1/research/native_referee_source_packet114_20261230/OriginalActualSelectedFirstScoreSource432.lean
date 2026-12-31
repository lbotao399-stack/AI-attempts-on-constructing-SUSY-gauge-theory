import OriginalActualHeldScorePrice432
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! First actual normalized score source for original (12.9):
the registered physical selected score is the previously derived
held Gaussian score plus actual held Haar score, valued only on
its true protected branch. The nonnegative P factor, its
measurability and polynomial cap are generated from this score. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace XuGap.OriginalActualSelectedFirstScoreSource432
open OriginalActualHeldInverseQuadraticScore432 OriginalActualHeldScorePrice432
variable {I:Type*} [Fintype I]

def protectedScore (A:Set (I→ℝ)) (a:ℂ) (Q C':Matrix I I ℝ)
    (u:(I→ℝ)→I→ℝ) (haar:(I→ℝ)→ℝ) (z:I→ℝ):ℂ:=by
  classical
  exact
    if z∈A then heldScore a Q C' z (u z)+(haar z:ℂ) else 0

def scorePrice (a:ℂ) (K D V R:ℝ):ℝ:=
  (Fintype.card I:ℝ)*K*D/2+‖a‖*(K*(1+V)+K*D*K)+R

theorem protectedScore_measurable (A:Set (I→ℝ)) (a:ℂ) (Q C':Matrix I I ℝ)
    (u:(I→ℝ)→I→ℝ) (haar:(I→ℝ)→ℝ)
    (hA:MeasurableSet A) (hu:Measurable u) (hhaar:Measurable haar):
    Measurable (protectedScore A a Q C' u haar):=by
  classical
  have hu' (i:I):Measurable (fun z=>u z i):=(measurable_pi_apply i).comp hu
  have hz (i:I):Measurable (fun z:I→ℝ=>z i):=measurable_pi_apply i
  unfold protectedScore
  apply Measurable.ite hA _ measurable_const
  unfold heldScore qdot
  fun_prop

theorem protectedScore_polynomial (A:Set (I→ℝ)) (a:ℂ) {Q C':Matrix I I ℝ} {K D V R:ℝ}
    (u:(I→ℝ)→I→ℝ) (haar:(I→ℝ)→ℝ)
    (hQ:RC Q K) (hC:RC C' D) (hV:0≤V) (hR:0≤R)
    (hu:∀ z∈A,energy (u z)≤V*(1+energy z))
    (hh:∀ z∈A,|haar z|≤R) (z:I→ℝ):
    ‖protectedScore A a Q C' u haar z‖≤scorePrice (I:=I) a K D V R*(1+energy z):=by
  classical
  have hE:0≤energy z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  by_cases hz:z∈A
  · rw [protectedScore,if_pos hz]
    have h1:=actual_held_score_price a hQ hC hV z (u z) (hu z hz)
    have h2:‖(haar z:ℂ)‖≤R:=by simpa using hh z hz
    unfold scorePrice
    have h3:=mul_nonneg hR hE
    exact (norm_add_le _ _).trans (by nlinarith)
  · rw [protectedScore,if_neg hz,norm_zero]
    apply mul_nonneg _ (by linarith)
    unfold scorePrice
    have hK:=hQ.nonneg
    have hD:=hC.nonneg
    positivity

/-- Exactly the P, hmP, hP language of the original native
selected Gaussian component. The actual measurable raw score and
complete original selected chart/velocity data are unchanged. -/
theorem actual_first_score_supplier (A:Set (I→ℝ)) (a:ℂ) {Q C':Matrix I I ℝ} {K D V R:ℝ}
    (u:(I→ℝ)→I→ℝ) (haar:(I→ℝ)→ℝ)
    (hA:MeasurableSet A) (hu:Measurable u) (hhaar:Measurable haar)
    (hQ:RC Q K) (hC:RC C' D) (hV:0≤V) (hR:0≤R)
    (hvel:∀ z∈A,energy (u z)≤V*(1+energy z)) (hh:∀ z∈A,|haar z|≤R):
    let score:=protectedScore A a Q C' u haar
    let P:=(fun z=>‖score z‖)
    let S:=scorePrice (I:=I) a K D V R
    0≤S ∧ Measurable P ∧ (∀ z,‖score z‖≤P z) ∧
      ∀ z,0≤P z ∧ P z≤S*(1+∑ i,(z i)^2)^1:=by
  dsimp only
  refine ⟨?_,(protectedScore_measurable A a Q C' u haar hA hu hhaar).norm,
    fun z=>le_rfl,fun z=>⟨norm_nonneg _,?_⟩⟩
  · unfold scorePrice
    have hK:=hQ.nonneg
    have hD:=hC.nonneg
    positivity
  · simpa [energy] using protectedScore_polynomial A a u haar hQ hC hV hR hvel hh z

end XuGap.OriginalActualSelectedFirstScoreSource432
#print axioms XuGap.OriginalActualSelectedFirstScoreSource432.protectedScore_measurable
#print axioms XuGap.OriginalActualSelectedFirstScoreSource432.protectedScore_polynomial
#print axioms XuGap.OriginalActualSelectedFirstScoreSource432.actual_first_score_supplier
