import ChargeLimit.Plaquettes.Mean

/-! Pack all coarse translates of one observable into the global energy. No assumption of invariance under a single fine step. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}

variable {f : GaugeField (N*2) → ℝ}

lemma orbit (β : ℝ) (hc : IsCutoff c) (hf : Continuous f) (s : Finset (Paper.Lattice N)) :
    mean β c (fun U => ∑ x ∈ s, f (move x U)) = s.card * mean β c f := by
  rw [sum β hc s (fun x U => f (move x U)) (fun x _ => hf.comp (move_cont x))]
  simp only [move,translate_mean β hc _ hf,Finset.sum_const,nsmul_eq_mul]

lemma pack (β : ℝ) (hc : IsCutoff c) (hf : Continuous f)
    (h : ∀ U, ∑ x, f (move x U) ≤ C * action U) :
    mean β c f ≤ C * (mean (N:=N) β c action / count N) := by
  have hs := continuous_finsetSum Finset.univ
    (fun x _ => hf.comp (move_cont (N:=N) x))
  have ht := mono (g:=fun U => C * action U) β hc hs (continuous_const.mul (Bulk.action_cont N)) h
  simp only [Function.comp_apply] at ht
  rw [orbit β hc hf,Finset.card_univ,TreeHaar.card_sites,
    const_mul] at ht
  rw [← mul_div_assoc,le_div_iff₀ (Bulk.Vpos _),mul_comm]
  exact ht

lemma turn_cont (y : Paper.Lattice N) (i j : Fin 4) :
    Continuous (fun U : GaugeField N => plaquette U y i j) := by
  unfold plaquette
  fun_prop

lemma energy_cont : Continuous energy := by
  have he : energy = fun g => chord g ^ 2 / 2 :=
    funext fun g => by linarith only [Force.energy_eq g]
  rw [he]
  exact (Gibbs.continuous_chord.pow 2).div_const _

end ChargeLimit.Plaquettes
