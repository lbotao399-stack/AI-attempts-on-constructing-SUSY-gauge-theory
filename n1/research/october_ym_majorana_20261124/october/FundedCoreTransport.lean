-- SPDX-License-Identifier: Apache-2.0
import FundedTrueSteps
import OctoberCoreQuota
import OctoberCorePrices
import YM.Independent.ConstructionRun

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Sharp
open YM YM.RG YM.SharpGram YM.OPE YM.OPE.Columns
open YM.PhysicalNext.Repeat.Legato Filter
open scoped Topology

theorem funded_true_steps {G : Gauge} (hG : G.Simple) {b : ℝ} (hb : 0 < b) :
    let R := Independent.fundedRun hG hb
    TrueSteps R.family R.w := by
  obtain ⟨T,W,_,_,_⟩ := (Independent.constructionRun hG hb).choose_spec
  exact Campaign.calibratedColumns W hG

/-- On the prescribed public Wilson run the degree-four transverse size has
    ultraviolet exponent zero along every choice of cutoffs and periods. -/
theorem funded_core_exponent {G : Gauge} (hG : G.Simple) {b : ℝ} (hb : 0 < b)
    (N p : ℕ → ℕ) (hN : ∀ᶠ k in atTop, k ≤ N k)
    (x : (Independent.fundedRun hG hb).family.label 4)
    (hx : 0 < ((Independent.fundedRun hG hb).family.labels.level 4).coeffSize
      (((Independent.fundedRun hG hb).family.labels.level 4).core x)) :
    let C := (Independent.fundedRun hG hb).family
    Tendsto (fun k => Real.log (coreQuota C 4 k (N k) (p k) x) / C.S.scale k) atTop (𝓝 0) := by
  let R := Independent.fundedRun hG hb
  let C := R.family
  obtain ⟨T,W,_,paid,_⟩ := (Independent.constructionRun hG hb).choose_spec
  let tickets := (paid.logPackage W hG).toTableTickets
  let J := juice C.path.levels
  let r := C.ref 4
  let v := (C.labels.level 4).coeffSize ((C.labels.level 4).core x)
  let q (k : ℕ) := coreQuota C 4 k (N k) (p k) x
  have vpos : 0 < v := hx
  have jpos (k : ℕ) : 0 < J k := zero_lt_one.trans_le (juice_pos ..)
  have jr := jpos r
  have base : Tendsto (fun k => Real.log v / C.S.scale k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop C.S.divergent
  have factor : Tendsto (fun k => Real.log (J k) / C.S.scale k) atTop (𝓝 0) :=
    (MergeProof.Ribbons.futon C).pitch
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using base.sub factor) (by simpa using base.add factor)
  all_goals
    filter_upwards [eventually_ge_atTop r,hN,C.S.divergent.eventually_gt_atTop 0] with k hr hk scale
    have est := core_prices_interval hG tickets 4 r k (N k) (p k) x le_rfl hr hk
    have atR : coreQuota C 4 r (N k) (p k) x = v := by
      unfold coreQuota
      rw [C.normalized R.makes (hr.trans hk)]
    change J r * coreQuota C 4 r (N k) (p k) x ≤ J k * ((C.S.a r / C.S.a k)^(4-4) * q k) ∧
      J r * q k ≤ J k * coreQuota C 4 r (N k) (p k) x at est
    simp only [atR, Nat.sub_self, pow_zero, one_mul] at est
    have ha := (le_mul_of_one_le_left vpos.le (juice_pos C.path.levels r)).trans est.1
    have hq : 0 < q k := (mul_pos_iff_of_pos_left (jpos k)).mp (vpos.trans_le ha)
    have hb' := (le_mul_of_one_le_left hq.le (juice_pos C.path.levels r)).trans est.2
    have lower := Real.log_le_log vpos ha
    have upper := Real.log_le_log hq hb'
    rw [Real.log_mul (jpos k).ne' hq.ne'] at lower
    rw [Real.log_mul (jpos k).ne' vpos.ne'] at upper
  · change Real.log v / C.S.scale k - Real.log (J k) / C.S.scale k ≤ Real.log (q k) / C.S.scale k
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [lower]) scale.le
  · change Real.log (q k) / C.S.scale k ≤ Real.log v / C.S.scale k + Real.log (J k) / C.S.scale k
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [upper]) scale.le

theorem funded_core_comparison {G : Gauge} (hG : G.Simple) {b : ℝ} (hb : 0 < b) (ε : ℝ) (he : 0 < ε) :
    let C := (Independent.fundedRun hG hb).family
    ∃ m₀ : ℕ, ∀ (m n N p : ℕ) (x : C.label 4), m₀ ≤ m → C.ref 4 ≤ m → m ≤ n → n ≤ N →
      coreQuota C 4 m N p x ≤ (C.S.a m/C.S.a n)^ε * coreQuota C 4 n N p x ∧
      coreQuota C 4 n N p x ≤ (C.S.a m/C.S.a n)^ε * coreQuota C 4 m N p x :=
  coreQuota_all_intervals hG (funded_true_steps hG hb) ε he

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.funded_true_steps
#print axioms OctoberRecovery.Sharp.funded_core_exponent
#print axioms OctoberRecovery.Sharp.funded_core_comparison
