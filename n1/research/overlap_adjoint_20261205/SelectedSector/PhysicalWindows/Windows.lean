import PhysicalWindows.Width
import PhysicalWindows.Gauge

/-! A physical test consists of positive held or free links and every color of those links. The active set may include additional variables. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open WindowJets ActualPhysicalWindowResidual851
open OccupiedCover ActualNativeFaceSelectorBall851 Sprint19
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {ρ μ M r y s : ℝ}

variable {X : Type} (pick : X ↪ ActualFiniteSU2OverlapU01.Link (l*m))

def locate : X × Fin 3 ↪ Coordinate (l*m) where
  toFun i := (pick i.1,i.2)
  inj' := fun _ _ e => Prod.ext (pick.injective (congrArg Prod.fst e)) (congrArg (fun z : Coordinate (l*m) => z.2) e)

def activeSet {n : ℕ} (live : Finset (ActualFiniteSU2OverlapU01.Link n)) :=
  live ×ˢ (Finset.univ : Finset (Fin 3))

def windows (live : Finset (ActualFiniteSU2OverlapU01.Link (l*m)))
    (sub : ∀ i, pick i ∈ live) (r : ℝ) (hr : 0 ≤ r) :
    Windows (X × Fin 3) (Coordinate (l*m)) where
  loc := locate pick
  active := activeSet live
  patch i := (roster l m r hr).patch (locate pick i)
  center _ := (roster l m r hr).center _
  live i := Finset.mem_product.mpr ⟨sub i.1,Finset.mem_univ _⟩

theorem selected_colors {n : ℕ} (live : Finset (ActualFiniteSU2OverlapU01.Link n)) :
    colors (activeSet live) :=
  fun _ _ _ h => Finset.mem_product.mpr ⟨(Finset.mem_product.mp h).1,Finset.mem_univ _⟩

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.locate
#print axioms XuGap.PhysicalWindows.activeSet
#print axioms XuGap.PhysicalWindows.windows
#print axioms XuGap.PhysicalWindows.selected_colors
