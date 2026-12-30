import PhysicalSector.Euclidean

/-! A fixed four-field test in the normalized finite law forces a non-Gaussian
component in any specified full-measure set. -/

noncomputable section
open MeasureTheory Filter Set GoT LatticeGap
open scoped Topology
namespace PhysicalSector

variable {tr : Trajectory} {R : Renormalization tr} {v : Vacua}
  {V : Fin 4 → Label} {f : Fin 4 → Test} {u : Fin 7 → E4}

def measured (R : Renormalization tr) (i N : ℕ) (V : Fin 4 → Label)
    (f : Fin 4 → Test) (u : Fin 7 → E4) : ℂ :=
  differences (shifts u) (fun t => R.corr i N V (moved f t)) 0

def component (v : Vacua) (l : v.Λ) (V : Fin 4 → Label) (f : Fin 4 → Test)
    (u : Fin 7 → E4) : ℂ :=
  differences (shifts u) (fun t => v.corr l V (moved f t)) 0

theorem iterated (hv : IsLatticeLimit R v) (V : Fin 4 → Label)
    (hf : TimeOrdered f) (hu : ∀ i, u i 0 = 0) :
    Integrable (fun l => component v l V f u) v.μ ∧ ∃ b : ℕ → ℂ,
    (∀ᶠ i in atTop, Tendsto (fun N => measured R i N V f u) atTop (𝓝 (b i))) ∧
    Tendsto b atTop (𝓝 (∫ l, component v l V f u ∂v.μ)) := by
  obtain ⟨box, lim⟩ := hv.converges
  have h := fun y (hy : spatial y) => lim 4 V (moved f y) (moved_ordered hf hy)
  have sp := shifts_spatial hu
  have z : spatial 0 := fun _ => rfl
  have i := differences_integral (μ := v.μ) (f := fun t l => v.corr l V (moved f t))
    sp z (fun t ht => (h t ht).2.1)
  refine ⟨i.1, fun j => differences (shifts u) (fun t => box j 4 V (moved f t)) 0, ?_, ?_⟩
  · exact differences_box (f := fun j N t => R.corr j N V (moved f t))
      (g := fun j t => box j 4 V (moved f t)) sp z (fun t ht => (h t ht).1)
  · unfold component
    rw [i.2]
    exact differences_limit (f := fun j t => box j 4 V (moved f t))
      (g := fun t => ∫ l, v.corr l V (moved f t) ∂v.μ) sp z (fun t ht => (h t ht).2.2)

/-- This is a lower bound on axis-ordered lattice words. The cutoff threshold
may depend on the period. No sector variable enters the bound. -/
def FourPoint (R : Renormalization tr) : Prop :=
  ∃ (V : Fin 4 → Label) (f : Fin 4 → Test) (u : Fin 7 → E4) (c : ℝ),
    (∀ j, V j ∈ Label.dim 6) ∧ TimeOrdered f ∧ (∀ i, u i 0 = 0) ∧ 0 < c ∧
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ ‖measured R i N V f u‖

theorem transferred_floor (hv : IsLatticeLimit R v) (hf : TimeOrdered f)
    (hu : ∀ i, u i 0 = 0) {c : ℝ}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ ‖measured R i N V f u‖) :
    c ≤ ‖∫ l, component v l V f u ∂v.μ‖ := by
  obtain ⟨-, b, hb, he⟩ := iterated hv V hf hu
  apply ge_of_tendsto he.norm
  filter_upwards [hb, h] with i hi hN using ge_of_tendsto hi.norm hN

theorem select (hv : IsLatticeLimit R v)
    (hw : ∀ᵐ l ∂v.μ, Wightman (v.T l)) {p : v.Λ → Prop} (hp : ∀ᵐ l ∂v.μ, p l)
    (hV : ∀ j, V j ∈ Label.dim 6) (hf : TimeOrdered f) (hu : ∀ i, u i 0 = 0)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ ‖measured R i N V f u‖) :
    ∃ l, p l ∧ c/2 < ‖component v l V f u‖ ∧ ¬ GaussFour (v.T l) := by
  haveI := v.prob
  have lower := transferred_floor hv hf hu h
  by_contra none
  have small : ∀ᵐ l ∂v.μ, ‖component v l V f u‖ ≤ c/2 := by
    filter_upwards [hp, hw, hv.continues, hv.dim] with l hl w con dim
    by_contra! large
    refine none ⟨l, hl, large, fun g => ?_⟩
    have mem (j) : v.read l (V j) ∈ (v.T l).dim 6 := by
      rw [dim]
      exact ⟨V j, hV j, rfl⟩
    have e : component v l V f u = 0 :=
      gaussian_euclidean w g mem (con 4 V) hf hu
    exact not_le_of_gt (half_pos hc) (by simpa [e] using large.le)
  have upper : ‖∫ l, component v l V f u ∂v.μ‖ ≤ c/2 := by
    simpa [Measure.real] using norm_integral_le_of_norm_le_const small
  exact not_le_of_gt (half_lt_self hc) (lower.trans upper)

#print axioms PhysicalSector.measured
#print axioms PhysicalSector.component
#print axioms PhysicalSector.iterated
#print axioms PhysicalSector.FourPoint
#print axioms PhysicalSector.transferred_floor
#print axioms PhysicalSector.select
end PhysicalSector
