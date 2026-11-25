-- SPDX-License-Identifier: Apache-2.0
import YM.FullVolume.Artes.Vogue
import YM.UVExtension.Reward.Lights
import YM.Push.PRICE_COMPILER.PathBudget

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.Lattice YM.Stationary YM.Stationary.Artes YM.UVExtension
open Filter
open scoped Topology

private theorem rios_levies {G : Gauge} {d : ℕ} (f g : ℕ → Atom G d) {u v ε : ℝ}
    (hu : u ≤ v) (h : SumBudget (Artes.kink f g v) ε) : Reward.Levies f g u ε := by
  let A := fun i => {f i with coeff := (f i).coeff-(g i).coeff}
  exact Push.PriceCompiler.sum_atoms_mono (F := A) h hu le_rfl

/-- The funded path-data convergence gives the original Reward.Envelope
    on every smaller width, including all four matched registers. -/
theorem rios_envelope {G : Gauge} {P : ℕ → PathData G} {q : PathData G} {u v : ℝ}
    (hu : u ≤ v) (H : ∀ ε > 0, ∀ᶠ N in atTop, Rios (p := P N) (q := q) v ε) :
    Reward.Envelope P q u := by
  refine ⟨(H 1 zero_lt_one).mono (fun N hN => hN.same),fun ε hε => ?_⟩
  filter_upwards [H ε hε] with N hN
  refine ⟨fun x => ?_,rios_levies _ _ hu hN.loop',rios_levies _ _ hu hN.three',
    rios_levies _ _ hu hN.four'⟩
  apply Push.AbsoluteSums.budget_mono (hN.row x) (fun j => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  intro j
  unfold Artes.drag
  rw [(hN.same.1 x j)]
  exact mul_le_mul_of_nonneg_left (Push.PriceCompiler.length_exp_mono _ hu) (abs_nonneg _)

/-- A stationary cadre gives the published path and scalar convergence
    at every smaller width on its own horizon. -/
theorem cadre_reward_ends {G : Gauge} {a : Levels G} {s : RG.Supply.Sheet G}
    {L : RG.Supply.Rolls s} {Q : Precision.PostCost L} {O : Precision.ChartRatio G}
    {J : Precision.Horizon a} {U : Precision.Kin J O} (h : Artes.Cadre Q U) :
    Reward.Ends a U.path U.alpha := by
  refine ⟨h.accounts,fun m => ?_⟩
  obtain ⟨q,v,_,width,convergence⟩ := Artes.nativity h m
  exact ⟨q,v,width,fun u hu => rios_envelope hu.le convergence⟩

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.rios_envelope
#print axioms OctoberRecovery.Sharp.cadre_reward_ends
