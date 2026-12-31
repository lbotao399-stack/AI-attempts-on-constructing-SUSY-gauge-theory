import ActualChronologicalProjectedSupport432

/-! Literal original output support identification. Populate output
with the complete original selected enlarged X_v (including mandatory
owner halos/collars), and prove all actual fine reads project inside.
Then the projected graph is the ORIGINAL X graph, not a new wider
or narrower graph. Its component ID is its own connected-component
quotient. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {V:Type*}(D:V→ActualOutputDecoratedRead N M)
variable (X:V→Finset (NativeSite M.val))

theorem actualProjectedSupportIsOriginal
    (hOut:∀v,(D v).output=X v)
    (hFine:∀v x,x∈decoratedSupport N (D v).fine→compoundNativeParent N M L cutN x∈X v)
    (v:V):projectedDecoratedSupport N M L cutN (D v)=X v:=by
  classical
  unfold projectedDecoratedSupport
  rw [hOut v]
  apply Finset.union_eq_right.mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
  exact hFine v x hx

theorem actualProjectedGraphIsOriginal
    (hOut:∀v,(D v).output=X v)
    (hFine:∀v x,x∈decoratedSupport N (D v).fine→compoundNativeParent N M L cutN x∈X v):
    actualProjectedDecoratedComponents N M L cutN D=XuGap.mixedPackingGraph944 X:=by
  have h: (fun v=>projectedDecoratedSupport N M L cutN (D v))=X:=
    funext (actualProjectedSupportIsOriginal N M L cutN D X hOut hFine)
  unfold actualProjectedDecoratedComponents
  rw [h]

abbrev ActualProjectedComponent : Type _ :=
  (actualProjectedDecoratedComponents N M L cutN D).ConnectedComponent

def actualProjectedComponentID (v:V):ActualProjectedComponent N M L cutN D:=
  (actualProjectedDecoratedComponents N M L cutN D).connectedComponentMk v

theorem actualProjectedComponentID_eq (i j:V):
    actualProjectedComponentID N M L cutN D i=actualProjectedComponentID N M L cutN D j↔
      (actualProjectedDecoratedComponents N M L cutN D).Reachable i j:=
  SimpleGraph.ConnectedComponent.eq

#print axioms actualProjectedSupportIsOriginal
#print axioms actualProjectedGraphIsOriginal
#print axioms actualProjectedComponentID_eq
end Step17Source.Occupied.HardTwo
