import TargetProductAtlas.TableSuffices
import TargetProductAtlas.EvenTable

/-! The countable identification step after fixed-period estimates, homogeneous fills and comparison. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}


variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

variable {D : Box k} {P : Path c N a β Z}

theorem table_result (P : Path c N a β Z) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) (h₀ : CenteredPoints G j)
    (B : MarkedOrders P) (h : EvenComparison P) (r : MarkedTable G j P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LatticeLimit G j c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) := by
  obtain ⟨φ,hφ,_,hb⟩ := selected_bounds P hs B h
  have hp := (marked_orders_iff P hs).mp B
  have he := (r.along hs E H h₀ hφ hb).limits E hb
  exact ⟨φ,hφ,lattice_of_products E (P.thin (φ := fun _ => φ) (fun _ => hφ))
    (hp.thin (φ := fun _ => φ) (fun _ => hφ)) he⟩

theorem table_root {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : Path c N a β Z) (hs : CenteredRows N c)
    (h₀ : CenteredPoints G j) (B : MarkedOrders P) (hc : EvenComparison P)
    (p : MarkedTable G j P)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills := by
  obtain ⟨φ,_,L⟩ := table_result P hs E H h₀ B hc p
  exact superYangMills_of_averageInputs
    ⟨V,o,o',j,d,δ,z,y,w,G,c,depths φ N,depths φ a,depths φ β,depths φ Z,span,L,E,H,laws,flux,h⟩

end
end TargetReconstruction.UniformOrder
