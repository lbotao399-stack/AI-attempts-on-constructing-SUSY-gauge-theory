import PairedWords.GaugeDraw
import Mathlib.MeasureTheory.Integral.Prod

/-! Extend the common history by a conditional law at identical held arguments. Neither independence nor a factorization of the past is used. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {p q : Ω → ℝ} {e : ℝ}
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
variable {a b : Ω → Z → ℝ} {r : ℝ}

def nextLaw (p : Ω → ℝ) (a : Ω → Z → ℝ) (w : Ω × Z) := p w.1 * a w.1 w.2

theorem Density.next [SFinite ν] [SFinite ρ] (hp : Density ν p)
    (ha : ∀ x, Density ρ (a x))
    (hm : AEStronglyMeasurable (nextLaw p a) (ν.prod ρ)) :
    Density (ν.prod ρ) (nextLaw p a) := by
  have hn (w : Ω × Z) : 0 ≤ nextLaw p a w := mul_nonneg (hp.pos _) ((ha _).pos _)
  have h₁ (x : Ω) : (∫ y, nextLaw p a (x,y) ∂ρ) = p x := by
    simp only [nextLaw,integral_const_mul,(ha x).unit,mul_one]
  have hi : Integrable (nextLaw p a) (ν.prod ρ) := by
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall (fun x =>
      (ha x).finite.const_mul (p x)),?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (hn _),h₁]
    exact hp.finite
  refine ⟨hn,hi,?_⟩
  rw [integral_prod _ hi]
  simp only [h₁,hp.unit]

structure DrawPair (ν : Measure Ω) (p q : Ω → ℝ) (e : ℝ) : Prop where
  left : Density ν p
  right : Density ν q
  ratio : ∀ x, Likelihood e (p x) (q x)

theorem DrawPair.same (h : Density ν p) : DrawPair ν p p 0 :=
  ⟨h,h,fun x => Likelihood.refl (h.pos x)⟩

theorem DrawPair.weaken (h : DrawPair ν p q e) (he : e ≤ r) : DrawPair ν p q r :=
  ⟨h.left,h.right,fun x => (h.ratio x).mono he⟩

theorem DrawPair.next [SFinite ν] [SFinite ρ] (h : DrawPair ν p q e)
    (g : ∀ x, DrawPair ρ (a x) (b x) r)
    (ha : AEStronglyMeasurable (nextLaw p a) (ν.prod ρ))
    (hb : AEStronglyMeasurable (nextLaw q b) (ν.prod ρ)) :
    DrawPair (ν.prod ρ) (nextLaw p a) (nextLaw q b) (e+r) :=
  ⟨h.left.next (fun x => (g x).left) ha,h.right.next (fun x => (g x).right) hb,
    fun w => (h.ratio w.1).mul ((g w.1).ratio w.2)⟩

theorem DrawPair.distance (h : DrawPair ν p q e) :
    ∫ x, |p x - q x| ∂ν ≤ e :=
  h.left.variation h.right (Eventually.of_forall h.ratio)

#print axioms PairedWords.nextLaw
#print axioms PairedWords.Density.next
#print axioms PairedWords.DrawPair
#print axioms PairedWords.DrawPair.same
#print axioms PairedWords.DrawPair.weaken
#print axioms PairedWords.DrawPair.next
#print axioms PairedWords.DrawPair.distance

end PairedWords
end
