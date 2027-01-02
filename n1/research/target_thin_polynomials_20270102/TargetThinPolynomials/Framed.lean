import TargetThinGluino.WordReach
import TargetThinPolynomials.Dictionary
import TargetThinPolynomials.Target

/-! Fixed structural choices at every grid. All dependence on the fit is in the norm of the row and the actual finite-dimensional mixing coefficients. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
theorem coordinates {f : ℕ → ℕ → Bare} (h : framed f) :
    ∃ (s : Finset Bare) (a : ℕ → ℕ → Bare → ℂ),
      ∀ m n, (∑ v ∈ s, a m n v • v) = f m n := by
  obtain ⟨M,⟨s,hs⟩,hf⟩ := h
  have ha (m n : ℕ) : f m n ∈ Submodule.span ℂ (s : Set Bare) := by
    rw [hs]
    exact hf m n
  choose a _ ha' using fun m n => Submodule.mem_span_finset.mp (ha m n)
  exact ⟨s,a,ha'⟩

theorem label_cost (aX : IsBare X F ι) (h : localSpan F) (v : X.R) :
    ∃ (u : Paper.Field → ℂ) (w : Bare) (s : Finset Bare)
      (a : ℕ → ℕ → Bare → ℂ) (q : ℕ) (b : Bare → ℝ),
      v = X.b u + ι w ∧ (∀ i, 0 ≤ b i) ∧
      (∀ m n, (∑ i ∈ s, a m n i • i) = F m n w) ∧
      ∀ m n (x : Lattice (K m n)), costs q
        (rowCost (Z m n) u + ∑ i ∈ s, ‖a m n i‖ * b i) (X.Φ m n v x) := by
  obtain ⟨u,w,rfl⟩ := aX.labels v
  obtain ⟨s,a,ha⟩ := coordinates (h w)
  obtain ⟨q,b,hb,hc⟩ := dictionary s id
  refine ⟨u,w,s,a,max 2 q,b,rfl,hb,ha,fun m n x => ?_⟩
  have hΦ : X.Φ m n (ι w) x = fun U => bareField x U (∑ i ∈ s, a m n i • id i) := by
    funext U
    simp only [aX.field,id_eq,ha]
  rw [map_add,Pi.add_apply,hΦ]
  exact (target_cost X u x).add (hc (a m n) _ x)

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.coordinates
#print axioms TargetThinPolynomials.label_cost
