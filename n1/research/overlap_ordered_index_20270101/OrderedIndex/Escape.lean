import OrderedIndex.Criterion
import OrderedIndex.Band

/-! For an individual observable one needs the absence of only finitely many exceptional counts. The dimension bound is fixed before either limit. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
namespace OrderedIndex

variable {tr : Trajectory} {P : Programme} {o : Ordered.Fields P} {G : Set Label}

def Escape (tr : Trajectory) : Prop :=
  ∀ b : ℕ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ᵐ U ∂linkMeasure (tr.size i N),
    gaugeDensity (tr.β i N) U ≠ 0 →
    modeCount (regulator tr i N) U ≤ b → (4 : ℤ) ∣ indexValue (regulator tr i N) U

theorem OnSupport.escape (h : OnSupport tr) : Escape tr := by
  intro b
  filter_upwards [h] with i a
  filter_upwards [a] with N c
  exact Eventually.of_forall fun U u _ => c U u

theorem Escape.vanish (e : Escape tr) (R : Renormalization tr) (w : Word) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, remainder R i N w = 0 := by
  obtain ⟨d,hc⟩ := word_dimension w
  let D := (w.map (fun _ => d)).sum
  filter_upwards [e (D/3)] with i hi
  filter_upwards [hi] with N a
  have eq : exceptional (regulator tr i N) (observed R i N w) =ᵐ[linkMeasure (regulator tr i N).geometry.n] 0 := by
    filter_upwards [a] with U use
    by_cases h : gaugeDensity (tr.β i N) U = 0
    · simp [exceptional,density,regulator,h]
    by_cases b : modeCount (regulator tr i N) U ≤ D/3
    · exact if_pos (use h b)
    rw [restriction R i N (fun _ => d) w hc]
    have g : ¬ visible D (modeCount (regulator tr i N) U) := by
      unfold visible
      omega
    exact if_neg g
  rw [remainder,bad, integral_congr_ae eq, Pi.zero_def, integral_zero, zero_div]

theorem of_escape (m : Late o.R0 G) (e : Escape P.tr) :
    ChargeTwo P G (zeroWords o) := by
  apply (criterion m).mpr
  intro s k hk V f z hf h hz ε he
  filter_upwards [s.hp.tendsto_atTop.eventually (e.vanish o.R0 (packet V f))] with i hi
  filter_upwards [s.hc.tendsto_atTop.eventually hi] with N hn
  change ‖remainder o.R0 (s.p i) (s.c N) (packet V f)‖ < ε
  rwa [hn,norm_zero]

end OrderedIndex

#print axioms OrderedIndex.OnSupport.escape
#print axioms OrderedIndex.Escape.vanish
#print axioms OrderedIndex.of_escape
