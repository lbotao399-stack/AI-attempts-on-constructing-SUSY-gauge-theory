-- SPDX-License-Identifier: Apache-2.0
import OctoberEndpoints

theorem YangMills.jointExistence : YangMills.JointExistence := OctoberRecovery.joint

theorem YMReview.Acceptance.combined_acceptance (g : YangMills.GaugeGroup)
    (hg : g.IsSimple) (b : ℝ) (hb : 0 < b) : YMReview.Acceptance.CombinedAcceptance g hg b :=
  OctoberRecovery.combined g hg b hb

open YangMills in
theorem YMReview.OPE.constructed (g : GaugeGroup) (hg : g.IsSimple) :
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ YMReview.OPE.CommonOPE T :=
  OctoberRecovery.ope g hg
