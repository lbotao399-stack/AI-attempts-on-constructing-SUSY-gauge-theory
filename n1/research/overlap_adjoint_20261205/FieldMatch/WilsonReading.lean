import WilsonLocal
import HeatControl

/-!
# One energy weight for a finite list of local fields and their remainder
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

variable {X Y : ℝ → ℝ → H →L[ℂ] H} {n b : ℕ} {δ : ℝ}

def wilsonTerms (c : Fin n → ℝ → ℂ) (O : Fin n → ℝ → H →L[ℂ] H)
    (t d : ℝ) := ∑ i, c i t • O i d

def wilsonLift (S : JointSpectrum H) (b : ℕ) (O : ℝ → H →L[ℂ] H) :=
  heatOperator S (fun _ => O) b 0

theorem wilson_lift (O : ℝ → H →L[ℂ] H)
    (hc : heatCompatible S (fun _ => O))
    (h : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ‖O K‖ ≤ C * K^m) :
    ∀ᶠ b : ℕ in atTop, ∀ d, 0 < d → weightedCut S (b+1) d (wilsonLift S b O) = O d := by
  obtain ⟨C,m,hC,h⟩ := h
  filter_upwards [eventually_ge_atTop m] with b hb
  exact (wilson_recovery hc le_rfl hC h hb).2.2

theorem wilson_remainder_bound (hc : heatCompatible S Y) (ctrl : heatControl S Y δ n)
    (hb : n ≤ b) (R : ℝ → H →L[ℂ] H)
    (h : ∀ t, 0 ≤ t → ∀ d, 0 < d → weightedCut S (b+1) d (R t) = Y t d) :
    ∀ᶠ t in atTop, ‖R t‖ ≤ ((1+4*2^b)*2) * Real.exp (-δ*t) := by
  filter_upwards [ctrl.1,eventually_ge_atTop 0] with t ht hp
  obtain ⟨_,price,cut⟩ := wilson_recovery hc hp (by positivity) ht.1 hb
  have e : R t = heatOperator S Y b t :=
    weighted_cut_unique S (b+1) fun d hd => (h t hp d hd).trans (cut d hd).symm
  rw [e,mul_assoc]
  exact price

theorem wilson_assemble (c : Fin n → ℝ → ℂ) (O : Fin n → ℝ → H →L[ℂ] H)
    (h : ∀ i t, 0 ≤ t → IntervalIntegrable (c i) volume 0 t)
    (orig : heatCompatible S X) (hx : wilsonGrowth X) (hm : wilsonMeasurable X)
    (coeff : ∀ i, ∀ᶠ b : ℕ in atTop, ∀ d, 0 < d →
      weightedCut S (b+1) d (wilsonLift S b (O i)) = O i d)
    (hc : heatCompatible S (X - wilsonTerms c O))
    (hd : 0 < δ) {m : ℕ} (ctrl : heatControl S (X - wilsonTerms c O) δ m) :
    ∀ᶠ b : ℕ in atTop, ∃ A : WilsonWord (H →L[ℂ] H),
      (∀ t, A.field t = heatOperator S X b t) ∧
      (∀ t, 0 ≤ t → ∀ d, 0 < d → weightedCut S (b+1) d (A.field t) = X t d) ∧
      (∀ d, 0 < d → ∀ t, weightedCut S (b+1) d (∑ i, A.c i t • A.O i) =
        wilsonTerms c O t d) ∧
      (∀ F, A.localPart F = ∑ i, F.value (c i) • wilsonLift S b (O i)) := by
  filter_upwards [wilson_local orig hx hm,eventually_all.mpr coeff,eventually_ge_atTop m]
    with b hX hO hb
  let V := fun i => wilsonLift S b (O i)
  let R := fun t => heatOperator S X b t - ∑ i, c i t • V i
  have hV (d : ℝ) (hd : 0 < d) (t : ℝ) :
      weightedCut S (b+1) d (∑ i, c i t • V i) = wilsonTerms c O t d := by
    simp only [V,map_sum,map_smul,fun i => hO i d hd,wilsonTerms]
  have hR (t : ℝ) (ht : 0 ≤ t) (d : ℝ) (hd : 0 < d) :
      weightedCut S (b+1) d (R t) = (X - wilsonTerms c O) t d := by
    rw [map_sub,hV d hd,hX.1 t ht d hd]
    rfl
  have int (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable R volume 0 t := by
    apply (hX.2 t ht).sub
    have e : (fun u => ∑ i, c i u • V i) = (∑ i, fun u => c i u • V i) := by
      funext u
      rw [Finset.sum_apply]
    rw [e]
    apply IntervalIntegrable.sum Finset.univ (f := fun i u => c i u • V i)
    intro i _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (h i t ht)).smul_const _
  let A : WilsonWord (H →L[ℂ] H) :=
    ⟨n,c,V,R,h,int,wilson_measurable int,_,δ,hd,wilson_remainder_bound hc ctrl hb R hR⟩
  have e (t) : A.field t = heatOperator S X b t := by
    change (∑ i, c i t • V i) + (heatOperator S X b t - ∑ i, c i t • V i) = _
    abel
  exact ⟨A,e,fun t ht d h' => by rw [e,hX.1 t ht d h'],hV,fun _ => rfl⟩

#print axioms XuGap.EnergyUnits.wilson_lift
#print axioms XuGap.EnergyUnits.wilson_remainder_bound
#print axioms XuGap.EnergyUnits.wilson_assemble

end EnergyUnits
end XuGap
