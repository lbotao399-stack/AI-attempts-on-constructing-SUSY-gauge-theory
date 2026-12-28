import WilsonDistance
import ShortControl

/-!
# Replace arbitrary fits by locally integrable coefficients on the same local labels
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

variable {n : ℕ} {X : ℝ → ℝ → H →L[ℂ] H} {O : Fin n → ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem wilson_diff_compatible (hx : heatCompatible S X)
    (ho : ∀ i, heatCompatible S (fun _ => O i)) (c : Fin n → ℝ → ℂ) :
    heatCompatible S (X - wilsonTerms c O) := by
  intro t ht d K hd hk
  simp only [Pi.sub_apply,wilsonTerms,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,hx t ht d K hd hk,fun i => ho i t ht d K hd hk]

theorem wilson_distance_iff (hg : S.cut 0 Ω = Ω)
    (hx : heatCompatible S X) (ho : ∀ i, heatCompatible S (fun _ => O i)) :
    wilsonDistance S Ω X O ↔ ∃ c : Fin n → ℝ → ℂ, shortTest S Ω X (wilsonTerms c O) := by
  constructor
  · intro h
    obtain ⟨c,C,p,hC,hp,h⟩ := wilson_distance_fit hg hx ho h
    exact ⟨c,.inl ⟨C,p,hC,hp,h⟩⟩
  rintro ⟨c,h⟩
  obtain ⟨C,p,hC,hp,h⟩ := short_test_bound hg (wilson_diff_compatible hx ho c) h
  refine ⟨C,p,hC,hp,?_⟩
  filter_upwards [h] with t ht
  obtain ⟨v,hv,h⟩ := ht
  refine Eventually.of_forall fun j => ?_
  have e : heatVector S Ω (X - wilsonTerms c O) t (j+1) = S.cut (j+1) v :=
    (h _ (le_add_of_nonneg_left (Nat.cast_nonneg j))).symm
  refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self (fun i => c i t))).trans ?_
  rw [dist_eq_norm,← wilson_vacuum_sub,e]
  exact ((S.cut _).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (S.cut_band _).contraction).trans hv)

theorem wilson_regularize (c : Fin n → ℝ → ℂ) (O : Fin n → ℝ → H →L[ℂ] H)
    (orig : heatCompatible S X) (hx : wilsonGrowth X) (hm : wilsonMeasurable X)
    (coeff : ∀ i, ∀ᶠ b : ℕ in atTop, ∀ d, 0 < d →
      weightedCut S (b+1) d (wilsonLift S b (O i)) = O i d)
    (hc : heatCompatible S (X - wilsonTerms c O))
    {δ : ℝ} (hd : 0 < δ) {m : ℕ} (ctrl : heatControl S (X - wilsonTerms c O) δ m) :
    ∀ᶠ b : ℕ in atTop, ∃ (P : (H →L[ℂ] H) →L[ℂ] (Fin n → ℂ))
      (W : WilsonWord (H →L[ℂ] H)), (∀ t, W.field t = heatOperator S X b t) ∧
      (∀ t, 0 ≤ t → ∀ d, 0 < d → weightedCut S (b+1) d (W.field t) = X t d) ∧
      (∀ d, 0 < d → ∀ t, weightedCut S (b+1) d (∑ i, W.c i t • W.O i) =
        wilsonTerms (fun i t => P (W.field t) i) O t d) ∧
      (∀ fp, W.localPart fp =
        ∑ i, fp.value (fun t => P (W.field t) i) • wilsonLift S b (O i)) ∧
      (∀ i t, 0 ≤ t → IntervalIntegrable (fun s => P (W.field s) i) volume 0 t) := by
  filter_upwards [wilson_local orig hx hm,eventually_all.mpr coeff,eventually_ge_atTop m]
    with b hX hO hb
  let V := fun i => wilsonLift S b (O i)
  let u (t : ℝ) := fun i => c i t
  let R := fun t => heatOperator S X b t - wilsonSynthesis V (u t)
  have recov (d : ℝ) (hd : 0 < d) (a : Fin n → ℂ) :
      weightedCut S (b+1) d (wilsonSynthesis V a) = ∑ i, a i • O i d := by
    change weightedCut S (b+1) d (∑ i, a i • wilsonLift S b (O i)) = _
    simp only [map_sum,map_smul,fun i => hO i d hd]
  have hR (t : ℝ) (ht : 0 ≤ t) (d : ℝ) (hd : 0 < d) :
      weightedCut S (b+1) d (R t) = (X - wilsonTerms c O) t d := by
    rw [map_sub,recov _ hd,hX.1 t ht d hd]
    rfl
  obtain ⟨P,W,field,sub,part,reg,_⟩ := wilson_projected_word V hX.2 u hd
    (wilson_remainder_bound hc ctrl hb R hR)
  refine ⟨P,W,field,fun t ht d h => by rw [field,hX.1 t ht d h],?_,?_,?_⟩
  · intro d h t
    rw [sub,← field t]
    exact recov d h (P (W.field t))
  · simp_rw [field]
    exact part
  simp_rw [field]
  exact reg

#print axioms XuGap.EnergyUnits.wilson_diff_compatible
#print axioms XuGap.EnergyUnits.wilson_distance_iff
#print axioms XuGap.EnergyUnits.wilson_regularize

end EnergyUnits
end XuGap
