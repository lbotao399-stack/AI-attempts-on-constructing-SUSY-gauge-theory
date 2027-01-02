import TargetThinPolynomials.Clear
import TargetThinPolynomials.Ordered

/-! A joint bound at specified lattice sites for original bare fields, without a supplied word expansion or support condition on outside factors. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {α : Type*} {w : List α} {t : α → ℕ}
  {x : α → Lattice (K m n)} {v : α → X.R}
theorem site_price {r M : ℕ} {d : α → ℕ} {b : α → ℝ} {B : ℝ}
    (hc : IsCutoff c) (hr : 0 < r) (hw : w.Pairwise (clearance t x r))
    (ha : ∀ a ∈ w, reaches X (t a) (v a))
    (hp : ∀ a ∈ w, costs (d a) (b a) (X.Φ m n (v a) (x a)))
    (hB : 0 ≤ B) (hm : (marked t x w).card ≤ M)
    (hv : ∀ P : List (Component (K m n)), P.length ≤ (w.map d).sum + M →
      centeredPrice β c P ≤ B * ‖vacuum (K m n) β c‖)
    (small : (M:ℝ)^2 * penalty r ≤ 1) :
    ‖expectation β c (reducedProduct t x (fun a => X.Φ m n (v a) (x a)) w 1 1) -
      expectation β c (originalProduct (fun a => X.Φ m n (v a) (x a)) w 1 1)‖ ≤
    602 * ((w.map b).prod * (2^((w.map d).sum/2)*B)) * (M:ℝ)^2 * Real.exp (-rate * r) := by
  obtain ⟨ι,fi,P,g,hq,hg,hl,hy⟩ := (costs.original hp).apply β c
  refine (physical_transfer t x _ w 1 1 Finset.univ P g hc hr hw
    (live_sites (v := v) hr hw ha) (fun i _ => X.tame _ _ _ _)
    (tame_const _) (tame_const _) hy hg hq hB hm hv small).trans ?_
  have g0 := Finset.sum_nonneg hg
  have p0 := g0.trans hl
  gcongr

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.site_price
