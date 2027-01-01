import YM.CF.Scree.Locus
/-! Original exact SHA-pinned declaration prefix for the evaluated test.
Only original Test, functional, numerator, evalNormalized declarations,
not full MirrorFunctional module. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Fixed
open Function NormedSpace Filter Metric Finset Lattice Wilson Cube MeasureTheory Spire
open SU Lat Fock Scroll Tulip Skye Scree RG Dial
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators Kronecker Topology
attribute [local instance] opCStarAlgebra
abbrev Test (N : Side) := Bkg (More N) → FC (Single N)

variable {N:Side}
def functional (F : Orbit N→ Phys N) (X : Test N):ℂ:=
  ∫ i:Orbit N, beamZ N (acts (X i.1) (F i))∂city N

section
open Paige Peaks Vault
variable {m B L:Side} {j:ℕ} {ho: Odd L.val} {Y:Pricing j L ho (Thread j)} {d:ℝ}
local notation "N_"=> mid m B

/-- Numerator evaluation in a finite block, with the extensive scalar offset kept (so
it can be called verbatim at the top). -/
def numerator (U:Grasp Y B d) (V:GramM (mid m B)) (F:Loom (mid m B)) : Test (mid m B) → ℂ :=
  functional (denZ V U F)

variable (U:Grasp Y B d) (V:GramM (mid m B)) (F:Loom (mid m B))

def evalNormalized (X: Test (mid m B)):ℂ:= numerator U V F X/ partitionZ V U F

end
end YM.CF.Fixed
#print axioms YM.CF.Fixed.functional
#print axioms YM.CF.Fixed.numerator
#print axioms YM.CF.Fixed.evalNormalized
