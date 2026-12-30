import PairedWords.Along

/-! The empty word and one insertion fix the reflected subtraction on each common limit. -/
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

theorem strict_sub (hp : Strict tr i μ δ A p) (e : q.Sublist p) :
    Strict tr i μ δ A q :=
  ⟨fun _ hz => hp.1 _ (e.subset hz),fun _ hz => hp.2.1 _ (e.subset hz),
    fun _ hz => hp.2.2.1 _ (e.subset hz),hp.2.2.2.sublist e⟩

theorem strict_empty : Strict tr i μ δ A [] := by
  simp [Strict,Inside]

theorem strict_one (hp : Strict tr i μ δ A p) {r : Mark} (hr : r ∈ p) :
    Strict tr i μ δ A [r] :=
  strict_sub hp (List.singleton_sublist.mpr hr)

def offset (D : Notes tr) (i : ℕ) (μ : Fin 4) (𝒰 : Ultrafilter ℕ) (r : Mark) :=
  value D i μ 𝒰 [] [r]

variable {r : Mark}

theorem Along.one (b : Along D i μ δ 𝒰) (h : Strict tr i μ δ D.G [r]) :
    Tendsto (fun N => changeOn D i N μ (meanO D.R) r) 𝒰 (𝓝 (offset D i μ 𝒰 r)) :=
  by
    have e (N : ℕ) : pairRead D i N μ [] [r] = changeOn D i N μ (meanO D.R) r := by
      simp only [pairRead,moved_excess,excess,doubled,reflW,shiftList,List.map_singleton,List.map_nil,List.reverse_nil,List.nil_append]
    simp only [← e]
    exact b.converges strict_empty h

theorem Along.opposite (b : Along D i μ δ 𝒰) (h : Strict tr i μ δ D.G [r]) :
    value D i μ 𝒰 [r] [] = conj (offset D i μ 𝒰 r) := by
  have H := b.finite (W := ![[],[r]]) (by
    intro j
    fin_cases j
    · exact strict_empty
    · exact h)
  exact (gram_hermitian H 1 0).symm

theorem Along.reflected (b : Along D i μ δ 𝒰) (h : Strict tr i μ δ D.G [r]) :
    Tendsto (fun N => changeOn D i N μ (meanO D.R) (reflM D.θ μ r)) 𝒰 (𝓝 (conj (offset D i μ 𝒰 r))) := by
  rw [← b.opposite h]
  have e (N : ℕ) : pairRead D i N μ [r] [] = changeOn D i N μ (meanO D.R) (reflM D.θ μ r) := by
    simp only [pairRead,moved_excess,excess,doubled,reflW,shiftList,List.map_singleton,List.map_singleton,List.reverse_singleton,List.append_nil]
  simp only [← e]
  exact b.converges h strict_empty

#print axioms PairedWords.strict_sub
#print axioms PairedWords.strict_empty
#print axioms PairedWords.strict_one
#print axioms PairedWords.offset
#print axioms PairedWords.Along.one
#print axioms PairedWords.Along.opposite
#print axioms PairedWords.Along.reflected

end PairedWords
end
