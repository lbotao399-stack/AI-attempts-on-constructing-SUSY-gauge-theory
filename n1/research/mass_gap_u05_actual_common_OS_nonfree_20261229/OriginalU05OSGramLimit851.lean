import XuGap.OriginalU05CommonCountableSubsequence851
import Mathlib.Analysis.Complex.Basic
open Filter Topology Finset
namespace XuGap.NativeSchwartz
noncomputable section
def originalU05OSGram851 {X : Type*} (W : X → X → ℂ)
    {ι : Type*} (J : Finset ι) (F : ι → X) (c : ι → ℂ) : ℂ :=
    ∑ i ∈ J, ∑ j ∈ J, star (c i) * c j * W (F i) (F j)
theorem originalU05OSGramTendsto851 {X ι : Type*}
    (Wn : ℕ → X → X → ℂ) (W : X → X → ℂ)
    (h : ∀ F G, Tendsto (fun n => Wn n F G) atTop (𝓝 (W F G)))
    (J : Finset ι) (F : ι → X) (c : ι → ℂ) :
    Tendsto (fun n => originalU05OSGram851 (Wn n) J F c) atTop
      (𝓝 (originalU05OSGram851 W J F c)) := by
  unfold originalU05OSGram851
  apply tendsto_finset_sum
  intro i hi
  apply tendsto_finset_sum
  intro j hj
  exact (h (F i) (F j)).const_mul _
theorem originalU05OSGramPositive851 {X ι : Type*}
    (Wn : ℕ → X → X → ℂ) (W : X → X → ℂ)
    (h : ∀ F G, Tendsto (fun n => Wn n F G) atTop (𝓝 (W F G)))
    (J : Finset ι) (F : ι → X) (c : ι → ℂ)
    (hpos : ∀ᶠ n in atTop, 0 ≤ (originalU05OSGram851 (Wn n) J F c).re) :
    0 ≤ (originalU05OSGram851 W J F c).re := by
  have ht := (Complex.continuous_re.continuousAt.tendsto).comp
    (originalU05OSGramTendsto851 Wn W h J F c)
  exact ge_of_tendsto (x := (atTop : Filter ℕ)) ht hpos
theorem originalU05OSGramIterated851 {X ι : Type*}
    (Wn : ℕ → ℕ → X → X → ℂ) (Wd : ℕ → X → X → ℂ)
    (W : X → X → ℂ)
    (s p : ℕ → ℕ)
    (hCut : ∀ d F G, Tendsto (fun n => Wn d (s n) F G) atTop (𝓝 (Wd d F G)))
    (hVol : ∀ F G, Tendsto (fun d => Wd (p d) F G) atTop (𝓝 (W F G)))
    (J : Finset ι) (F : ι → X) (c : ι → ℂ)
    (hpos : ∀ d, ∀ᶠ n in atTop, 0 ≤ (originalU05OSGram851 (Wn (p d) (s n)) J F c).re) :
    0 ≤ (originalU05OSGram851 W J F c).re := by
  refine originalU05OSGramPositive851 (fun d => Wd (p d)) W hVol J F c ?_
  exact Eventually.of_forall fun d => originalU05OSGramPositive851 (fun n => Wn (p d) (s n))
    (Wd (p d)) (hCut (p d)) J F c (hpos d)
#print axioms originalU05OSGramTendsto851
#print axioms originalU05OSGramPositive851
#print axioms originalU05OSGramIterated851
end
end XuGap.NativeSchwartz
