import PairedWords.Likelihood
import Mathlib.Tactic.LinearCombination

/-! For each draw at fixed earlier arguments, remove the normalizers by comparing two copies of the price. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {p q : Ω → ℝ} {e : ℝ}

structure Density (ν : Measure Ω) (p : Ω → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  finite : Integrable p ν
  unit : ∫ x, p x ∂ν = 1

theorem Density.variation (hp : Density ν p) (hq : Density ν q)
    (h : ∀ᵐ x ∂ν, Likelihood e (p x) (q x)) :
    ∫ x, |p x - q x| ∂ν ≤ e := by
  have hc := (hp.finite.add hq.finite).const_mul (e/2)
  have hd := (hp.finite.sub hq.finite).abs
  refine (integral_mono_ae hd hc (h.mono fun _ hx => hx.price)).trans ?_
  rw [integral_const_mul,integral_add' hp.finite hq.finite,hp.unit,hq.unit]
  exact le_of_eq (by ring)

theorem Density.ratio (hp : Density ν p) (hq : Density ν q)
    (he : 0 ≤ e) (h : ∀ x y, p x * q y ≤ Real.exp e * (q x * p y)) (x : Ω) :
    Likelihood e (p x) (q x) := by
  refine ⟨he,hp.pos x,hq.pos x,?_,?_⟩
  · have hm := integral_mono (hq.finite.const_mul (p x))
      ((hp.finite.const_mul (q x)).const_mul (Real.exp e)) (h x)
    simpa only [integral_const_mul,hp.unit,hq.unit,mul_one] using hm
  · have hm := integral_mono (hp.finite.const_mul (q x))
      ((hq.finite.const_mul (p x)).const_mul (Real.exp e))
      (fun y => by simpa only [mul_comm (p y),mul_comm (q y)] using h y x)
    simpa only [integral_const_mul,hp.unit,hq.unit,mul_one] using hm

def Tilted (p base cost : Ω → ℝ) (β : ℝ) : Prop :=
  ∃ z : ℝ, ∀ x, p x = z * Real.exp (-β * cost x) * base x

omit [MeasurableSpace Ω] in
theorem tilted_cross {base cost : Ω → ℝ} {β γ : ℝ}
    (a : Tilted p base cost β) (b : Tilted q base cost γ) (x y : Ω) :
    p x * q y = Real.exp ((β-γ) * (cost y - cost x)) * (q x * p y) := by
  obtain ⟨u,hp⟩ := a
  obtain ⟨v,hq⟩ := b
  have he : Real.exp (-β * cost x) * Real.exp (-γ * cost y) =
      Real.exp ((β-γ) * (cost y - cost x)) *
        (Real.exp (-γ * cost x) * Real.exp (-β * cost y)) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  simp only [hp,hq]
  linear_combination (u * v * base x * base y) * he

#print axioms PairedWords.Density
#print axioms PairedWords.Density.variation
#print axioms PairedWords.Density.ratio
#print axioms PairedWords.Tilted
#print axioms PairedWords.tilted_cross

end PairedWords
end
