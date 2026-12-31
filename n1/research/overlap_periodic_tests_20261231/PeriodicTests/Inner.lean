import PeriodicTests.Closure
import LatticeDag.SectorNodes

/-! At a fixed period of A the finite-cutoff bound may have its own derivative order. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open Set LatticeDag.Compact

variable {k : ℕ} (D : Fin k → Submodule ℂ Test)
    (Λ : ℕ → ℕ → MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)

/-- This hypothesis has no common cutoff, period, seminorm or bound in the test variables. -/
def BoundedReadings : Prop :=
  ∀ f : Fin k → Test, (∀ j, f j ∈ D j) → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖Λ i N f‖ ≤ C

def InnerBound (i : ℕ) : Prop :=
  ∃ (C : ℝ) (t : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ f : Fin k → Test,
    (∀ j, f j ∈ D j) → ‖Λ i N f‖ ≤ C * semi t f

theorem inner_bound (hD : ∀ j, IsClosed (D j : Set Test)) (hc : ∀ i N, Continuous (Λ i N))
    (h : BoundedReadings D Λ) : ∀ᶠ i in atTop, InnerBound D Λ i := by
  have near := baire D hD Λ hc fun f hf => by
    obtain ⟨C, hC⟩ := h f hf
    exact hC.mono fun _ hi => ⟨C, hi⟩
  filter_upwards [near] with i hsecond
  obtain ⟨U, hU, M, hb⟩ := hsecond
  obtain ⟨t, δ, hδ, ht⟩ := ((schwartz_withSeminorms ℂ E4 ℂ).mem_nhds_iff 0 U).mp hU
  refine ⟨(δ⁻¹) ^ k * |M|, t, by positivity, ?_⟩
  filter_upwards [hb] with N hN f hf
  refine scale D (Λ i N) (t.sup (schwartzSeminormFamily ℂ E4 ℂ)) hδ
    (fun g hg => (hN g fun j => ⟨(hg j).1, ht ?_⟩).trans (le_abs_self M)) f hf
  rw [Seminorm.mem_ball, sub_zero]
  exact (hg j).2

theorem inner_closure {i : ℕ} (b : InnerBound D Λ i) {S : Set (BoxSpace D)} {M : ℝ}
    (h : ∀ y ∈ S, ∀ᶠ N in atTop, ‖Λ i N (unpack D y)‖ ≤ M) {x} (hx : x ∈ closure S) :
    ∀ᶠ N in atTop, ‖Λ i N (unpack D x)‖ ≤ M + 1 := by
  obtain ⟨C, t, _, hb⟩ := b
  exact closure_bound D (t.sup (schwartzSeminormFamily ℂ E4 ℂ)) C
    (LatticeDag.Sectors.sup_continuous t) (Λ i) hb h hx one_pos

end PeriodicTests

#print axioms PeriodicTests.inner_bound
#print axioms PeriodicTests.inner_closure
