import SharedExtract

/-!
# Two ordered limits of both original integrals with a common advancing UV sequence
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable (A : Boxes S)

variable {d : ℝ} {l : ℕ → ℕ}

def prices (v : Chosen p S C a r J R e) (d : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (vacuumPriceFloor S) S.upper ×ˢ Set.Icc (pairPriceFloor v) (S.upper*Real.exp d)

def readings (b : Micro S) (K : ℕ) := (b.vac.compensated,(b.pair K).compensated)

theorem prices_closed (v : Chosen p S C a r J R e) (d : ℝ) : IsCompact (prices v d) :=
  isCompact_Icc.prod isCompact_Icc

structure Admissible (v : Chosen p S C a r J R e) (w : VacuumTime S C a r W)
    (d : ℝ) (A : Boxes S) (l : ℕ → ℕ) : Prop where
  growth : StrictMono l
  larger : ∀ i, periodIndex S.x A.i ≤ l i
  holds : ∀ i, ∀ᶠ j in atTop, available v w d (A.fixed (l i) j)

structure OrderedBoxes (v : Chosen p S C a r J R e) (w : VacuumTime S C a r W)
    (d : ℝ) (A : Boxes S) (l : ℕ → ℕ) where
  base : Admissible v w d A l
  φ : ℕ → ℕ
  ψ : ℕ → ℕ
  fine : StrictMono φ
  large : StrictMono ψ
  finite : ℕ → ℝ × ℝ
  out : ℝ × ℝ
  inner : ∀ i, finite i ∈ prices v d ∧ Tendsto
    (fun j => readings (A.fixed (l i) (φ j)) (3^p.j)) atTop (𝓝 (finite i))
  outer : out ∈ prices v d ∧ Tendsto (fun i => finite (ψ i)) atTop (𝓝 out)

theorem select_pair (h : Admissible v w d A l) : Nonempty (OrderedBoxes v w d A l) := by
  have i (i : ℕ) : ∀ᶠ j in atTop, readings (A.fixed (l i) j) (3^p.j) ∈ prices v d := by
    filter_upwards [h.holds i] with j x
    exact (compensated_margins x).2.2
  obtain ⟨f,y,φ,ψ,a,b,p,q⟩ := ordered_selection
    (fun i j => readings (A.fixed (l i) j) (3^p.j)) _ (prices_closed v d) i
  exact ⟨⟨h,φ,ψ,a,b,f,y,p,q⟩⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.prices_closed
#print axioms XuGap.MagneticGrid.select_pair
