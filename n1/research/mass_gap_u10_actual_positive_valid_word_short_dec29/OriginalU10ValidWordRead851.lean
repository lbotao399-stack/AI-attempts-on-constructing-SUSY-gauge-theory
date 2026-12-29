import XuGap.OriginalU10ValidWordSyntax851
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {W H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (G:OriginalU10ValidWordChart851 W)
 (read:OriginalU10ValidIndex851 G→H)
/-- Linear continuation of the actual original valid raw word reading.
No vector assigned to an arbitrary negative-time Schwinger word. -/
def originalU10ValidRawRead851:OriginalU10ValidRaw851 G→ₗ[ℂ]H:=
  Finsupp.linearCombination ℂ read
@[simp] theorem originalU10ValidRawRead_basis851 (L:OriginalU10ValidIndex851 G):
    originalU10ValidRawRead851 G read (originalU10ValidBasis851 G L)=read L:=by
  simp [originalU10ValidRawRead851,originalU10ValidBasis851]
theorem originalU10ValidRawRead_dense851
    (hDense:Dense (↑(Submodule.span ℂ (Set.range read)):Set H)):
    Dense (↑(LinearMap.range (originalU10ValidRawRead851 G read)):Set H):=by
  simpa [originalU10ValidRawRead851,Finsupp.range_linearCombination] using hDense

variable (ω:List W→ℂ)
 (hGram:∀ L K:OriginalU10ValidIndex851 G,⟪read L,read K⟫_ℂ=
   ω (L.val.reverse.map G.reflection++K.val))
/-- Labelwise reflection and map commute for Euclidean labels, not a
claim of OS states for the reflected negative words. -/
theorem originalU10ValidReflectionWord851 (q:ℕ)(L K:List OriginalU10ShortAtom851):
    (L.map (G.normAtom q)).reverse.map G.reflection++K.map (G.normAtom q)=
      (L.reverse.map originalU10ShortAtomReflect851++K).map (G.normAtom q):=by
  simp [List.map_reverse,List.map_map,List.map_append,Function.comp_def,G.reflect_label]

include hGram in
theorem originalU10ValidRawTwoGram851 (q:ℕ):
    ⟪originalU10ValidRawRead851 G read (originalU10ValidA851 G q (originalU10ValidUnit851 G)),
      originalU10ValidRawRead851 G read (originalU10ValidA851 G q (originalU10ValidUnit851 G))⟫_ℂ=
      ω (originalU10ShortTwoWord851.map (G.normAtom q)):=by
  rw [originalU10ValidUnit851]
  simp only [originalU10ValidA_basis851,originalU10ValidRawRead_basis851,hGram,
    originalU10ValidFirst_word851]
  have he:=originalU10ValidReflectionWord851 G q [⟨false,0⟩] [⟨false,0⟩]
  change ([G.normAtom q ⟨false,0⟩]:List W).reverse.map G.reflection++[G.normAtom q ⟨false,0⟩]=_ at he
  rw [he,originalU10ShortTwoWord_reflect851]
include hGram in
theorem originalU10ValidRawFourGram851 (q T:ℕ):
    ⟪originalU10ValidRawRead851 G read (originalU10ValidHeat851 G ((T:ℝ)*G.scale q)
      (originalU10ValidB851 G q (originalU10ValidA851 G q (originalU10ValidUnit851 G)))),
      originalU10ValidRawRead851 G read (originalU10ValidHeat851 G ((T:ℝ)*G.scale q)
      (originalU10ValidB851 G q (originalU10ValidA851 G q (originalU10ValidUnit851 G))))⟫_ℂ=
      ω ((originalU10ShortFourWord851 G.epsilon (T:ℝ)).map (G.normAtom q)):=by
  rw [originalU10ValidUnit851]
  simp only [originalU10ValidA_basis851,originalU10ValidB_basis851,originalU10ValidHeat_basis851,
    originalU10ValidRawRead_basis851,hGram,originalU10ValidHeatPair_word851,
    originalU10ValidReflectionWord851,originalU10ShortFourWord_reflect851]
#print axioms originalU10ValidRawRead_dense851
#print axioms originalU10ValidRawTwoGram851
#print axioms originalU10ValidRawFourGram851
end
end XuGap.NativeSchwartz
