import TargetLabelMotion.Detect
import TargetLabelMotion.Rank

/-! Filling the faithful clause. Only the evaluation of the given quotient
on disjoint words is used, with no regularity of its word functional. -/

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
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V} {W' : Word V → ℂ}

theorem faithful_of_detection (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (limit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (test : detectable X W) :
    ∀ u, π (X.b u) = 0 → X.b u = 0 := by
  rw [rank_test h,Fintype.linearIndependent_iff]
  intro a ha
  have e : π (X.b (expand a)) = π 0 := by simpa [expand] using ha
  have eq : a = 0 := by
    by_contra hn
    obtain ⟨q,hq⟩ := test a hn
    apply hq
    obtain ⟨L,hL⟩ := limiting_row hc hp hS hW q
    rw [← limit _ (q.disjoint _), q.factored e, limit _ (q.disjoint _), hL, map_zero]
  exact fun i => congrFun eq i

theorem faithful_of_minor (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (limit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    {q : Index → Slot X.R} (hw : witness X c β φ ψ q) :
    ∀ u, π (X.b u) = 0 → X.b u = 0 :=
  faithful_of_detection h hc hp hS hW limit (can_detect hc hp hS hW hw)

end
end TargetLabelMotion

#print axioms TargetLabelMotion.faithful_of_detection
#print axioms TargetLabelMotion.faithful_of_minor
