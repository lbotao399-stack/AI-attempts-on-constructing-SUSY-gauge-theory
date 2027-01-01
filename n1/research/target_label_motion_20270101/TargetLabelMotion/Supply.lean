import TargetLabelMotion.Measured
import TargetLabelMotion.Turns

/-! This construction has the exact output type requested at the nonpositive
energy branch of the one-list root. The section exists by bare_section. -/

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

def from_measurements (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (he : Equivariant ref)
    {q : Index → Slot Bare} (panel : test p N c β mix ref φ ψ q)
    (s : profiles W →ₗ[ℂ] Bare) (e : ∀ v, projection hc hp hS hW (ι (s v)) = v)
    {o : Ops (profiles W)}
    {d : Fin 4 → profiles W →ₗ[ℂ] profiles W}
    {δ : Fin 2 → profiles W →ₗ[ℂ] profiles W} {z y w : ℂ}
    {R : Fin 4 → profiles W} {n : Fin 4 → Fin 4 → profiles W → ℂ}
    (hr : ∀ A B : SL2, RightAngle A B → ∀ v,
      projection hc hp hS hW (X.turn (A,B) • ι v) = o.rot (A,B) (projection hc hp hS hW (ι v)))
    (hs : ∀ r, projection hc hp hS hW (X.θ • r) = o.star (projection hc hp hS hW r))
    (a : ∀ l, oriented l →
      projection hc hp hS hW (ι (ref (removeTime (covariance (upper 1) l)))) =
      o.rot (upper 1,upper 1) (projection hc hp hS hW (ι (ref (removeTime (unit l))))))
    {M : Submodule ℂ (profiles W)} (finite : FiniteDimensional ℂ M)
    (approximated : Approximated (pull W ι s) M)
    (momentum : MomentumOn (pull W ι s) M)
    (algebra : AlgebraOn (pull W ι s) M d δ (fun α => o.adjointVariation (δ α)))
    (variation : LowerVariation o (pull W ι s) M (read X (projection hc hp hS hW)) d δ z y R n)
    (laws : LowerLaws (pull W ι s) M (read X (projection hc hp hS hW)) d δ z y w)
    (flux : UpperFluxLaws o (pointsOf (pull W ι s)) (read X (projection hc hp hS hW)) δ z y)
    (interaction : ShortDistance o (pointsOf (pull W ι s)) (read X (projection hc hp hS hW))) :
    LimitData X W :=
  atLimit h (onto hc hp hS hW)
    (bare_turns h hc hp hS hW mono hn he hr) hs
    ((bare_shear hc hp hS hW mono hn).mpr a)
    ((exact_rank h hc hp hS hW mono hn).mpr ⟨q,panel⟩)
    (original hc hp hS hW s e) finite approximated momentum algebra variation laws flux interaction

end
end TargetLabelMotion

#print axioms TargetLabelMotion.from_measurements
