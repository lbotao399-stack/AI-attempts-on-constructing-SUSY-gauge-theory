import TargetCellBounds.CapContinuity
import TargetCellBounds.VolumeRows

/-! Choose cutoff depths once. The canonical comparison can then be restricted to the same subsequence. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {P : UniformOrder.Path c N a β Z} {D : Box k}


theorem CanonicalRow.thin {R : ℕ → Regulator} {s : Fin k → Orders} {C E b : ℝ}
    (h : CanonicalRow R c l D s C E b) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    CanonicalRow (R ∘ φ) c l D s C E b := by
  obtain ⟨g,hg⟩ := h
  have ht := hφ.tendsto_atTop
  let G : Grid (R ∘ φ) b := ⟨g.m ∘ φ,g.H ∘ φ,g.h ∘ φ,g.d,fun n => g.positive _,
    g.width,fun n => g.many _,fun n => g.cells _,g.shrinking.comp ht,g.side.comp ht,
    ht.eventually g.compatible⟩
  refine ⟨G,fun u hu => ?_⟩
  obtain ⟨A,hA,he⟩ := hg u hu
  exact ⟨A ∘ φ,ht.eventually hA,he.comp ht⟩

theorem EvenComparison.restrict (h : EvenComparison P) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    EvenComparison (P.thin (φ := fun _ => φ) (fun _ => hφ)) := by
  intro k hk l hw D hD b hb
  obtain ⟨C,E,s,hC,hR,ht⟩ := h k hk l hw D hD b hb
  exact ⟨C,E,s,hC,hR,ht.mono fun m hm => hm.thin hφ⟩

theorem selected_bounds (P : UniformOrder.Path c N a β Z) (hs : CenteredRows N c)
    (B : MarkedOrders P) (h : EvenComparison P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CutoffLimits c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      BoundedProducts c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) := by
  obtain ⟨φ,hφ,hc⟩ := ((marked_orders_iff P hs).mp B).compact
  have hs' : CenteredRows (depths φ N) c := hs.mono fun m hm => hφ.tendsto_atTop.eventually hm
  exact ⟨φ,hφ,hc,(h.restrict hφ).bounded hs' hc⟩

end
end TargetReconstruction.Cells
