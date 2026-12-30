import PhysicalSector.CentralPolynomial
import LatticeDag.Symmetry

/-! Real amplitude polynomials with smooth spatial coefficients.
The spacetime derivative leaves the amplitude untouched. -/
noncomputable section
open LatticeGap LatticeDag.Symmetry Polynomial
open scoped ContDiff
namespace PhysicalSector

inductive JetPolynomial : (ℝ → R4 → Fin 3 → ℂ) → Prop where
  | fixed {v : R4 → Fin 3 → ℂ} : ContDiff ℝ ∞ v → JetPolynomial (fun _ => v)
  | add {v w} : JetPolynomial v → JetPolynomial w →
      JetPolynomial (fun t x => v t x + w t x)
  | times {v} : JetPolynomial v → JetPolynomial (fun t x => (t : ℂ) • v t x)

variable {v : ℝ → R4 → Fin 3 → ℂ}

theorem JetPolynomial.smooth (h : JetPolynomial v) (t : ℝ) : ContDiff ℝ ∞ (v t) := by
  induction h with
  | fixed a => exact a
  | add _ _ a b => exact a.add b
  | times _ a => exact a.const_smul _

theorem JetPolynomial.coordinate (h : JetPolynomial v) (x : R4) (j : Fin 3) :
    ∃ p : Polynomial ℂ, ∀ t : ℝ, scalarAt ℂ t p = v t x j := by
  induction h with
  | @fixed f _ => exact ⟨C (f x j), scalarAt_C _⟩
  | add _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p+q, fun t => by rw [map_add, hp, hq]; rfl⟩
  | times _ a =>
    obtain ⟨p,hp⟩ := a
    exact ⟨X*p, fun t => by rw [map_mul, scalarAt_X, hp]; rfl⟩

theorem JetPolynomial.deriv (h : JetPolynomial v) (μ : Fin 4) :
    JetPolynomial (fun t => partialD μ (v t)) := by
  induction h with
  | fixed a => exact .fixed (partialD_smooth μ a)
  | @add f g a b i j =>
    have eq (t : ℝ) : partialD μ (fun x => f t x + g t x) =
        fun x => partialD μ (f t) x + partialD μ (g t) x := by
      funext x
      unfold partialD
      rw [fderiv_add ((a.smooth t).differentiable (by norm_num) x)
        ((b.smooth t).differentiable (by norm_num) x)]
      rfl
    simp_rw [eq]
    exact .add i j
  | times a i =>
    simp_rw [fun t : ℝ => partialD_smul (t:ℂ) (a.smooth t) μ]
    exact .times i

theorem JetPolynomial.crossed (h : JetPolynomial v) {u : R4 → Fin 3 → ℂ}
    (hu : ContDiff ℝ ∞ u) : JetPolynomial (fun t x => cross (u x) (v t x)) := by
  induction h with
  | fixed a => exact .fixed (cross_smooth hu a)
  | add _ _ i j =>
    have e (a b c : Fin 3 → ℂ) : cross a (b + c) = cross a b + cross a c := map_add (crossL a) b c
    simp_rw [e]
    exact .add i j
  | times _ i =>
    simp_rw [cross_smul_right]
    exact .times i

#print axioms PhysicalSector.JetPolynomial
#print axioms PhysicalSector.JetPolynomial.smooth
#print axioms PhysicalSector.JetPolynomial.coordinate
#print axioms PhysicalSector.JetPolynomial.deriv
#print axioms PhysicalSector.JetPolynomial.crossed
end PhysicalSector
