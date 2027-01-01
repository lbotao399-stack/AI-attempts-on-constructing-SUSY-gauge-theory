import TargetFree.Embedding

/-! Six actual polynomials in the link/gluino subalgebra. All four seam
multipliers at the central site are one, including at a boundary site. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

def letter (i : Axis) (a : Fin 3) : Bare :=
  ⟨fun _ => bareGluino (0,i,a),Algebra.subset_adjoin (Or.inr ⟨(0,i,a),rfl⟩)⟩

def spinPair (u : Plane) : Bare :=
  ∑ a, letter u.val.1 a * letter u.val.2 a

variable {n : ℕ+} (x : Lattice n) (U : GaugeField (n*2))

def atSite : Bare →ₐ[ℂ] Grassmann n :=
  (seenGluinos x).comp ((Pi.evalAlgHom ℂ (fun _ : Links => Gluinos) (seenLinks x U)).comp Bare.val)

theorem atSite_eq (v : Bare) : atSite x U v = bareField x U v := rfl

theorem letter_eq (i : Axis) (a : Fin 3) :
    atSite x U (letter i a) = gluino (x,i,a) := by
  change seenGluinos x (bareGluino (0,i,a)) = _
  simp only [seenGluinos,bareGluino,ExteriorAlgebra.map_apply_ι,
    Finsupp.linearCombination_single,one_smul,map_smul]
  simp [seamSign,ZMod.coe_valMinAbs,gluino]

def colourPair (i j : Axis) : Grassmann n :=
  ∑ a, gluino (x,i,a) * gluino (x,j,a)

theorem read_spinPair (u : Plane) :
    bareField x U (spinPair u) = colourPair x u.val.1 u.val.2 := by
  rw [← atSite_eq]
  simp only [spinPair,map_sum,map_mul,letter_eq,colourPair]

theorem swap_colourPair (i j : Axis) :
    colourPair x i j + colourPair x j i = 0 := by
  unfold colourPair
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ => ExteriorAlgebra.ι_add_mul_swap _ _

end
end TargetFree

#print axioms TargetFree.letter
#print axioms TargetFree.spinPair
#print axioms TargetFree.atSite
#print axioms TargetFree.atSite_eq
#print axioms TargetFree.letter_eq
#print axioms TargetFree.colourPair
#print axioms TargetFree.read_spinPair
#print axioms TargetFree.swap_colourPair
