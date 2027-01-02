import TargetThinVolume.Cell

/-! The inner cutoff floor may depend on the period. Only a neighborhood of the final reading needs to be fixed in advance. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

def stages : Filter (ℕ × ℕ) := atTop.curry atTop

theorem twice {A : Type} [TopologicalSpace A] {f : ℕ × ℕ → A}
    {g : ℕ → A} {y : A} (h : Tendsto g atTop (𝓝 y))
    (a : ∀ᶠ i in atTop, Tendsto (fun n => f (i,n)) atTop (𝓝 (g i))) :
    Tendsto f stages (𝓝 y) := by
  refine tendsto_nhds.mpr fun s hs hy => eventually_curry_iff.mpr ?_
  filter_upwards [a,h (hs.mem_nhds hy)] with i l e
  exact l (hs.mem_nhds e)

def readout (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (k : ℕ × ℕ) := X.value c β (ψ k.1) (φ k.2)

theorem selected (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W₀)
    (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    {w : Word X.R} (a : Disjoined w) :
    Tendsto (fun k => readout X c β φ ψ k w) stages (𝓝 (W₀ w)) := by
  refine twice (hW w a) ?_
  filter_upwards [TargetLabelMotion.eventual_separation grow a] with i b
  exact hS (ψ i) w b

end
end TargetThinNull

#print axioms TargetThinNull.stages
#print axioms TargetThinNull.twice
#print axioms TargetThinNull.readout
#print axioms TargetThinNull.selected
