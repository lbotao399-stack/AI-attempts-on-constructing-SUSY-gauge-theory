import Recovered.Choice

/-! Thin the common cutoff once. Each finite initial family of periods may have its own cofinal success set. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W} {b₀ : Terms s.scale}
variable {F : Boxes S} {I : ℕ → ℕ} {z₀ : SectorLimits F I}
variable {R : ℕ → ℝ} {P : ∀ k, 0 < R k} {Z : ShellSelection P z₀}
variable {h₀ : C(PairBox,ℝ)}

variable (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v u : Terms s.scale} (z₁ : ShellSelection P z₀)


theorem diagonal {G : ℕ → ℕ → Prop} (h : ∀ n : ℕ, ∃ᶠ j in atTop, ∀ i ≤ n, G i j) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ i j, i ≤ j → G i (q j) := by
  have b : ∀ n b : ℕ, ∃ j, b < j ∧ ∀ i ≤ n, G i j := fun n b => by
    obtain ⟨j,y,l⟩ := ((h n).and_eventually (eventually_gt_atTop b)).exists
    exact ⟨j,l,y⟩
  choose f a e using b
  let q : ℕ → ℕ := Nat.rec (f 0 0) (fun n x => f (n+1) x)
  refine ⟨q,strictMono_nat_of_lt_succ (fun n => a (n+1) (q n)),fun i j t => ?_⟩
  cases j with
  | zero => exact e 0 0 i t
  | succ n => exact e (n+1) (q n) i t

#print axioms XuGap.MagneticGrid.Recovered.diagonal

end XuGap.MagneticGrid.Recovered
end
