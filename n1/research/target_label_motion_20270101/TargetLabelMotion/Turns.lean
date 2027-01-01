import TargetLabelMotion.Quotient
import TargetLabelMotion.Limit

/-! Test the right angles on the bare summand and the single extra shear on
the reference polynomials. The adjoint is still required on the raw space. -/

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

variable {o : Ops (profiles W)}

theorem bare_turns (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (he : Equivariant ref)
    (hr : ∀ A B : SL2, RightAngle A B → ∀ v,
      projection hc hp hS hW (X.turn (A,B) • ι v) = o.rot (A,B) (projection hc hp hS hW (ι v))) :
    ∀ A B : SL2, RightAngle A B → ∀ r,
      projection hc hp hS hW (X.turn (A,B) • r) = o.rot (A,B) (projection hc hp hS hW r) := by
  intro A B ab r
  obtain ⟨M,t,_⟩ := angleMatrix A B ab
  obtain ⟨u,v,rfl⟩ := h.labels r
  have a := hr A B ab (ref u)
  rw [h.turn A B ab _ _ (he A B M ab t u)] at a
  rw [smul_add, map_add,map_add, map_add,h.turn_target A B M ab t, hr A B ab v,
    projected hc hp hS hW mono hn, projected hc hp hS hW mono hn, a]

theorem bare_shear (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref) :
    oneMatrix X (projection hc hp hS hW) o ↔
    ∀ l, oriented l →
      projection hc hp hS hW (ι (ref (removeTime (covariance (upper 1) l)))) =
      o.rot (upper 1,upper 1) (projection hc hp hS hW (ι (ref (removeTime (unit l))))) := by
  simp only [oneMatrix, projected hc hp hS hW mono hn]

theorem untimed_reference (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref) :
    read X (projection hc hp hS hW) =
      projection hc hp hS hW ∘ₗ ι ∘ₗ ref ∘ₗ removeTime := by
  apply LinearMap.ext
  intro u
  exact projected hc hp hS hW mono hn _

end
end TargetLabelMotion

#print axioms TargetLabelMotion.bare_turns
#print axioms TargetLabelMotion.bare_shear
#print axioms TargetLabelMotion.untimed_reference
