import TargetLabelMotion.Null

/-! The canonical quotient represented by all its separated measurements.
The codomain is determined by W alone. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}

variable {R : Type} [AddCommGroup R] [Module ℂ R]

def profiles (F : Word R → ℂ) : Submodule ℂ (Slot R → ℂ) :=
  Submodule.span ℂ (Set.range fun r : R => fun q : Slot R => F (q.fill r))

def projection (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W) :
    X.R →ₗ[ℂ] profiles W where
  toFun r := ⟨fun q => W (q.fill r),Submodule.subset_span ⟨r,rfl⟩⟩
  map_add' r s := by
    apply Subtype.ext
    funext q
    obtain ⟨L,hL⟩ := limiting_row hc hp hS hW q
    change W (q.fill (r+s)) = W (q.fill r) + W (q.fill s)
    rw [hL,hL,hL,map_add]
  map_smul' z r := by
    apply Subtype.ext
    funext q
    obtain ⟨L,hL⟩ := limiting_row hc hp hS hW q
    change W (q.fill (z • r)) = z • W (q.fill r)
    rw [hL,hL,map_smul]

theorem onto (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W) :
    Function.Surjective (projection hc hp hS hW) := by
  let L := (profiles W).subtype.comp (projection hc hp hS hW)
  have he : profiles W ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact ⟨r,rfl⟩
  intro v
  obtain ⟨r,hr⟩ := he v.property
  exact ⟨r,Subtype.ext hr⟩

theorem same_profile (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W) (r s : X.R) :
    projection hc hp hS hW r = projection hc hp hS hW s ↔
    ∀ q : Slot X.R, W (q.fill r) = W (q.fill s) := by
  exact ⟨fun e => congrFun (congrArg Subtype.val e),fun e => Subtype.ext (funext e)⟩

theorem profile_zero (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W) (r : X.R) :
    projection hc hp hS hW r = 0 ↔ ∀ q : Slot X.R, W (q.fill r) = 0 := by
  exact ⟨fun e => congrFun (congrArg Subtype.val e),fun e => Subtype.ext (funext e)⟩

end
end TargetLabelMotion

#print axioms TargetLabelMotion.profiles
#print axioms TargetLabelMotion.projection
#print axioms TargetLabelMotion.onto
#print axioms TargetLabelMotion.same_profile
#print axioms TargetLabelMotion.profile_zero
