import PairedWords.Congruence
import PairedWords.Recover

/-! Recover both bounded entries and approximate positivity for the modified readings at fixed period. -/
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
variable {z : ScalarMap} {L : Mark → ℂ}

theorem Compatible.pairs (h : Compatible D i μ δ z)
    (hb : FixedPairs D i μ δ) (hf : FixedForms D i μ δ) :
    FixedPairs (resetScalar D z) i μ δ := by
  intro p q hp hq
  apply recover_bound
  intro 𝒱 hv
  have b : Along D i μ δ 𝒱 := ⟨hv,hb,hf⟩
  obtain ⟨L,hL⟩ := h _ b
  exact ⟨_,b.project hL hp hq⟩

theorem Compatible.forms (h : Compatible D i μ δ z)
    (hb : FixedPairs D i μ δ) (hf : FixedForms D i μ δ) :
    FixedForms (resetScalar D z) i μ δ := by
  intro k W hw a η he
  refine recover_positive _ ?_ he
  intro 𝒱 hv
  have b : Along D i μ δ 𝒱 := ⟨hv,hb,hf⟩
  obtain ⟨L,hL⟩ := h _ b
  have ht := quadratic_limit (M := fun N x y => pairRead (resetScalar D z) i N μ (W x) (W y))
    (L := fun x y => projected (value D i μ 𝒱) L (W x) (W y))
    (fun x y => b.project hL (hw x) (hw y)) a
  obtain ⟨t,ht₀,e⟩ := b.centered_gram W L hw a
  rw [e] at ht
  exact ⟨t,ht₀,ht⟩

#print axioms PairedWords.Compatible.pairs
#print axioms PairedWords.Compatible.forms

end PairedWords
end
