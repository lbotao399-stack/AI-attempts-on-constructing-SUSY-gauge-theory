import PairedWords.TranslateFamily
import PairedWords.GridBound
import PairedWords.HalfBox

/-! One-point bounds on all strict profiles in a common band, from the pair with the vacuum. -/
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
variable {R : ℝ} {V : Label} {f : Test} {v : E4}

def deviation (D : Notes tr) (i N : ℕ) (μ : Fin 4) (V : Label) (f : Test) :=
  meanO D.R i N V (shiftT (delta tr μ N) f) - D.z i N V (shiftT (delta tr μ N) f)

theorem dev_vacuum (N : ℕ) :
    deviation D i N μ V f = pairRead D i N μ [] [(V,f)] := by
  refine (moved_excess D i N μ (V,f)).trans ?_
  simp only [pairRead,excess,doubled,shiftList,reflW,List.map_nil,List.reverse_nil,
    List.nil_append,List.map_singleton]

def ScalarRegular (D : Notes tr) (i : ℕ) (V : Label) : Prop :=
  ∀ N, IsLinearMap ℂ (D.z i N V) ∧ Continuous (D.z i N V)

def deviationMap (h : ScalarRegular D i V) (μ : Fin 4) (N : ℕ) : Test →L[ℂ] ℂ :=
  let M : Test →L[ℂ] ℂ := ⟨IsLinearMap.mk' _ (mean_linear D i N V),mean_continuous D i N V⟩
  let P : Test →L[ℂ] ℂ := ⟨IsLinearMap.mk' _ (h N).1,(h N).2⟩
  (M-P).comp (slide (delta tr μ N))

theorem deviationMap_apply (h : ScalarRegular D i V) (μ : Fin 4) (N : ℕ) (f : Test) :
    deviationMap h μ N f = deviation D i N μ V f := by
  simp only [deviationMap,ContinuousLinearMap.comp_apply,slide_eq]
  rfl

theorem OnGrid.band_control (g : OnGrid D i μ) (hz : ScalarRegular D i V)
    (hv : V ∈ D.G) (hd : 0 < δ) :
    ∃ (p : Seminorm ℂ Test) (C : ℝ), Continuous p ∧
      ∀ᶠ N in atTop, ∀ f : Test, tsupport f ⊆ band tr i μ δ →
        ‖deviation D i N μ V f‖ ≤ C * p f := by
  simp_rw [← deviationMap_apply hz]
  apply support_control _ band_closed
  intro f hf
  simp only [deviationMap_apply,dev_vacuum]
  exact g.bounds _ hd _ _ strict_empty (strict_mark.mpr ⟨hv,hf⟩)

#print axioms PairedWords.deviation
#print axioms PairedWords.dev_vacuum
#print axioms PairedWords.ScalarRegular
#print axioms PairedWords.deviationMap
#print axioms PairedWords.deviationMap_apply
#print axioms PairedWords.OnGrid.band_control

end PairedWords
end
