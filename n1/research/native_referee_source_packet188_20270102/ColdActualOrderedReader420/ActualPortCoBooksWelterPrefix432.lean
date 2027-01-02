import YM.CF.Reflect.Center
import YM.CF.Pastry.Pie
import YM.CF.Petal.Event
import YM.CF.Cubes.Pavilion
import YM.CF.Phase.Law
/-! Exact actual original Ave.Tower support/degree-price declarations,
literal slices of the original source; full Tower module not imported.
No new local log or independent source price. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Ave
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators Topology
open Fock SU Lat Cube Phase Phase.Sample Mir RP MeasureTheory NormedSpace Branch Lattice Tenant Function Pastry Petal Manifest Finset
attribute [local instance] opCStarAlgebra
abbrev EdgeN (m B : Side) := CSide m B
abbrev Elf (m B : Side) := Xmind m B
abbrev Hearth (m B : Side) := LeanV (Elf m B)
abbrev Ewe (m B : Side) := ↥(ribbon (Elf m B))
abbrev Briar (m B : Side) (e : ℝ) := {U:Skin m B // Guard U e}
abbrev Acres (m : Side) := Seal (Index m)
abbrev Court (m B : Side) := Geometry (EdgeN m B)
variable {m B : Side} {e H : ℝ}
def mount (m B : Side) (X : Acres m) := X.biUnion (room m B)
def brigade (m B : Side) (X : Acres m) := Finset.univ.filter (α:=Hearth m B) fun i=> carrier (EdgeN m B) i.2∈ mount m B X -- tune
lemma mount_up : Monotone (mount m B) := by intro x y h i g; obtain ⟨a,p,k⟩:=mem_biUnion.mp g; exact mem_biUnion.mpr ⟨a,h p,k⟩
lemma brigade_up : Monotone (brigade m B) := by
  intro X Y g i h; exact mem_filter.mpr ⟨mem_univ _,mount_up g (mem_filter.mp h).2⟩
def routeS (g : Court m B) (U : Briar m B e) : Briar m B e := ⟨Lattice.gauge g U.val,Guard.cov U.property g⟩
abbrev balls (m B : Side) (g : Court m B) := conjG matter (g ∘ node (N:=EdgeN m B))
def routeM (m B : Side) (g : Court m B) := Pastry.fold (closeV (n:=Elf m B) (balls m B g))
def welter (m B : Side) (e H : ℝ) (p : 1≤H) : Lodge (Index m) (Ewe m B) (Briar m B e) (Court m B) where
  toBell:= shelf H p (brigade m B) brigade_up
  zone S U V:= Agrees (mount m B S) U.val V.val
  grows g h:= fun _ u k=> h _ (mount_up g u) (mount_up g k)
  pick:= routeS (m:=m) (B:=B)
  rule := routeM m B
  ct g:= (routeM m B g).toLinearMap.continuous_of_finiteDimensional
end YM.CF.Ave
end
#print axioms YM.CF.Ave.welter
