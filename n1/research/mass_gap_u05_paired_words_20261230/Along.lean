import PairedWords.Recenter
import PairedWords.Cone

/-! Take all limits at the same period and on the same ultrafilter. Only pointwise boundedness on reflected pairs is used. -/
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

def FixedPairs (D : Notes tr) (i : ℕ) (μ : Fin 4) (δ : ℝ) : Prop :=
  ∀ p q : Word, Strict tr i μ δ D.G p → Strict tr i μ δ D.G q →
    ∃ K : ℝ, ∀ᶠ N in atTop, ‖pairRead D i N μ p q‖ ≤ K

def FixedForms (D : Notes tr) (i : ℕ) (μ : Fin 4) (δ : ℝ) : Prop :=
  ∀ (k : ℕ) (W : Fin k → Word), (∀ j, Strict tr i μ δ D.G (W j)) →
    ∀ c : Fin k → ℂ, ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop,
      CloseForm (fun x y => pairRead D i N μ (W x) (W y)) c η

def value (D : Notes tr) (i : ℕ) (μ : Fin 4) (𝒰 : Ultrafilter ℕ) (p q : Word) :=
  limUnder (𝒰 : Filter ℕ) fun N => pairRead D i N μ p q

structure Along (D : Notes tr) (i : ℕ) (μ : Fin 4) (δ : ℝ) (𝒰 : Ultrafilter ℕ) : Prop where
  cofinal : (𝒰 : Filter ℕ) ≤ atTop
  pairs : FixedPairs D i μ δ
  forms : FixedForms D i μ δ

theorem Along.converges (b : Along D i μ δ 𝒰)
    (hp : Strict tr i μ δ D.G p) (hq : Strict tr i μ δ D.G q) :
    Tendsto (fun N => pairRead D i N μ p q) 𝒰 (𝓝 (value D i μ 𝒰 p q)) := by
  obtain ⟨K,h⟩ := b.pairs p q hp hq
  exact ultra_lim (h.filter_mono b.cofinal)

theorem Along.finite (b : Along D i μ δ 𝒰) {W : Fin k → Word}
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    Gram (fun x y => value D i μ 𝒰 (W x) (W y)) := by
  intro c
  apply real_limit (quadratic_limit (M := fun N x y => pairRead D i N μ (W x) (W y))
    (fun x y => b.converges (hw x) (hw y)) c)
  exact fun ε he => (b.forms k W hw c ε he).filter_mono b.cofinal

theorem Along.gram (b : Along D i μ δ 𝒰) {I : Type} [Fintype I] (W : I → Word)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    Gram (fun x y => value D i μ 𝒰 (W x) (W y)) := by
  let e := Fintype.equivFin I
  have hm := b.finite (W := fun j => W (e.symm j)) (fun j => hw _)
  simpa using hm.pullback e

#print axioms PairedWords.FixedPairs
#print axioms PairedWords.FixedForms
#print axioms PairedWords.value
#print axioms PairedWords.Along
#print axioms PairedWords.Along.converges
#print axioms PairedWords.Along.finite
#print axioms PairedWords.Along.gram

end PairedWords
end
