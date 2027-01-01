import TargetLabelMotion.Quotient
import TargetLabelMotion.BareTest

/-! Faithfulness of the actual observed quotient has a two-sided finite-lattice
criterion. The implication to an arbitrary realization needs no converse assumption. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

theorem exact_rank (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref) :
    (∀ u, projection hc hp hS hW (X.b u) = 0 → X.b u = 0) ↔
      ∃ q : Index → Slot Bare, test p N c β mix ref φ ψ q := by
  rw [← bare_detection h hc hp hS hW mono hn]
  constructor
  · intro f a ha
    by_contra! hz
    apply ha
    apply direct_expansion
    exact (direct h _).mp (f _ ((profile_zero hc hp hS hW _).mpr hz))
  · intro d u e
    have r := (direct h _).mpr (remainder u)
    rw [map_sub, sub_eq_zero] at r
    rw [r] at e ⊢
    by_cases ha : reduce u = 0
    · simp [ha,expand]
    obtain ⟨q,hq⟩ := d _ ha
    exact False.elim (hq ((profile_zero hc hp hS hW _).mp e q))

theorem any_quotient (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V} {W' : Word V → ℂ}
    (limit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    {q : Index → Slot Bare} (hq : test p N c β mix ref φ ψ q) :
    ∀ u, π (X.b u) = 0 → X.b u = 0 :=
  faithful_of_detection h hc hp hS hW limit
    ((bare_detection h hc hp hS hW mono hn).mpr ⟨_,hq⟩)

/-- Every separated word gives the same answer for every pair of sections. -/
theorem section_independent (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {s t : profiles W →ₗ[ℂ] Bare} (a : ∀ v, projection hc hp hS hW (ι (s v)) = v)
    (b : ∀ v, projection hc hp hS hW (ι (t v)) = v)
    (w : Word (profiles W)) (hw : Disjoined w) : pull W ι s w = pull W ι t w := by
  have e := original hc hp hS hW s a _ (relabel_ok (ι ∘ t) hw)
  have rw' : (relabel (ι ∘ t) w).map (fun x => (projection hc hp hS hW x.1,x.2)) = w := by
    simp [relabel, Function.comp_def, b]
  rw [rw'] at e
  exact e

end
end TargetLabelMotion

#print axioms TargetLabelMotion.exact_rank
#print axioms TargetLabelMotion.any_quotient
#print axioms TargetLabelMotion.section_independent
