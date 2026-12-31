import PairedWords.Singleton

/-! Limits for the right and left changes of scalar. All tests use one and the same ultrafilter. -/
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

structure Changes (D : Notes tr) (i : ℕ) (μ : Fin 4) (δ : ℝ)
    (z : ScalarMap) (𝒰 : Ultrafilter ℕ) (L : Mark → ℂ) : Prop where
  right : ∀ {r}, Strict tr i μ δ D.G [r] →
    Tendsto (fun N => changeOn D i N μ z r) 𝒰 (𝓝 (L r))
  left : ∀ {r}, Strict tr i μ δ D.G [r] →
    Tendsto (fun N => changeOn D i N μ z (reflM D.θ μ r)) 𝒰 (𝓝 (conj (L r)))

def Compatible (D : Notes tr) (i : ℕ) (μ : Fin 4) (δ : ℝ) (z : ScalarMap) : Prop :=
  ∀ 𝒰, Along D i μ δ 𝒰 → ∃ L, Changes D i μ δ z 𝒰 L

theorem exact_compatible : Compatible D i μ δ (meanO D.R) :=
  fun _ b => ⟨_,b.one,b.reflected⟩

structure BoundedChange (D : Notes tr) (i : ℕ) (μ : Fin 4) (δ : ℝ) (z : ScalarMap) : Prop where
  bounded : ∀ r, Strict tr i μ δ D.G [r] →
    ∃ C : ℝ, ∀ᶠ N in atTop, ‖changeOn D i N μ z r‖ ≤ C
  reflects : ∀ r, Strict tr i μ δ D.G [r] →
    Tendsto (fun N => changeOn D i N μ z (reflM D.θ μ r) -
      conj (changeOn D i N μ z r)) atTop (𝓝 0)

theorem BoundedChange.compatible (h : BoundedChange D i μ δ z) :
    Compatible D i μ δ z := by
  intro 𝒱 b
  let f := (𝒱 : Filter ℕ)
  let limitR := fun r => limUnder f (fun N => changeOn D i N μ z r)
  have ht (r : Mark) (hr : Strict tr i μ δ D.G [r]) :
      Tendsto (fun N => changeOn D i N μ z r) f (𝓝 (limitR r)) := by
    obtain ⟨C,hC⟩ := h.bounded r hr
    exact ultra_lim (hC.filter_mono b.cofinal)
  refine ⟨limitR,fun {r} hr => ht r hr,?_⟩
  intro r hr
  have hu := ((h.reflects r hr).mono_left b.cofinal).add
    ((Complex.continuous_conj.tendsto _).comp (ht r hr))
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hu

#print axioms PairedWords.Changes
#print axioms PairedWords.Compatible
#print axioms PairedWords.exact_compatible
#print axioms PairedWords.BoundedChange
#print axioms PairedWords.BoundedChange.compatible

end PairedWords
end
