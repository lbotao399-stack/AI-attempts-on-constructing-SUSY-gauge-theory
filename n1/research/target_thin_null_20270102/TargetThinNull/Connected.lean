import TargetThinNull.Side

/-! The subtraction uses a single vacuum and a spectator on the right. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

def connected {A : Type} (F : Word A → ℂ) (D : SumOf A) (q : Word A) : ℂ :=
  applySum F (extend D q) - applySum F D * F q

theorem subtract (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W₀)
    (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    {D : SumOf X.R} {q : Word X.R} (d : Disjoined q)
    (a : ∀ t ∈ D, Disjoined (t.2 ++ q)) :
    Tendsto (fun k => connected (readout X c β φ ψ k) D q)
      stages (𝓝 (connected W₀ D q)) :=
  (with_spectator hS hW grow a).sub
    ((standalone hS hW grow a).mul (selected hS hW grow d))

end
end TargetThinNull

#print axioms TargetThinNull.connected
#print axioms TargetThinNull.subtract
