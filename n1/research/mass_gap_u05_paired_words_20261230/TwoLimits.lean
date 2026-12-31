import PairedWords.FixedEstimates

/-! Take N to infinity before t. The marked-array rate may use the one-twentieth power of any diverging scale separation. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
open TwistedVacuum
variable {W : Fin k → Word} {M ε c : ℝ} {t N : ℕ}

def tailRate (Q : ℕ → ℝ) (t : ℕ) := (Q t) ^ (-(1/20 : ℝ))

theorem tail_limit {Q : ℕ → ℝ} (h : Tendsto Q atTop atTop) :
    Tendsto (tailRate Q) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/20)).comp h

def Estimates (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∃ (d : ℕ) (B : ℝ) (Q : ℕ → ℝ), 1 ≤ B ∧ Tendsto Q atTop atTop ∧
    ∀ᶠ t in atTop, ∃ (M : ℝ) (e : ℕ → ℕ → ℝ), 1 ≤ M ∧ Feedback e ∧
      ∀ᶠ N in atTop, Nonempty (FixedEstimates D i N μ W t d B M (tailRate Q t) e)

theorem Estimates.two_scales (h : Estimates D i μ W) : TwoScales D i μ W := by
  obtain ⟨d,B,Q,hb,hq,ht⟩ := h
  have hs := (tail_limit hq).const_mul (startBound B d)
  rw [mul_zero] at hs
  refine ⟨_,hs,?_⟩
  filter_upwards [ht,hq.eventually (eventually_ge_atTop 0)] with t ht' hq'
  obtain ⟨m,e,hm,hf,hn⟩ := ht'
  refine ⟨m^2,sq_nonneg _,?_⟩
  filter_upwards [hn,eventually_ge_atTop t] with N hN htN
  obtain ⟨f⟩ := hN
  exact f.transfer hb hm hf htN (Real.rpow_nonneg hq' _)

theorem Estimates.compare (h : Estimates D i μ W) : Comparison D i μ W :=
  h.two_scales.compare

#print axioms PairedWords.tailRate
#print axioms PairedWords.tail_limit
#print axioms PairedWords.Estimates
#print axioms PairedWords.Estimates.two_scales
#print axioms PairedWords.Estimates.compare

end PairedWords
end
