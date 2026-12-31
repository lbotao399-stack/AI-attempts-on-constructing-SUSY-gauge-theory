import LatticeCharacter.Labels

/-! Four unnormalised Fourier projectors on the actual label quotient. They preserve the dimension filtration. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace LatticeCharacter

/-- The fourth roots, with the sign convention of the undotted gluino. -/
def Root (z : ℂ) : Prop := z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I

def project (z : ℂ) (V : Label) : Label :=
  V + z^3 • lQuarter V + z^2 • lQuarter (lQuarter V) + z • lQuarter (lQuarter (lQuarter V))

theorem Root.four {z : ℂ} (h : Root z) : z^4 = 1 := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
  rcases h with rfl|rfl|rfl|rfl <;> simp [Complex.I_sq]

theorem eigen {z : ℂ} (h : Root z) (V : Label) :
    lQuarter (project z V) = z • project z V := by
  simp only [project,map_add,map_smul,lQuarter_four,smul_add,smul_smul,
    show z*z^3 = 1 by rw [← pow_succ',h.four],one_smul]
  module

theorem resolve (V : Label) :
    project 1 V + project (-1) V + project Complex.I V + project (-Complex.I) V = (4 : ℂ) • V := by
  simp only [project,show ∀ c : ℂ, (-c)^3 = -(c^3) from fun c => by ring, neg_sq,Complex.I_sq,
    show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  module

theorem project_dim (n : ℕ) (z : ℂ) {V : Label} (hv : V ∈ Label.dim n) :
    project z V ∈ Label.dim n := by
  have h := lQuarter_dim n V hv
  have i := lQuarter_dim n _ h
  exact (Label.dim n).add_mem ((Label.dim n).add_mem ((Label.dim n).add_mem hv
    ((Label.dim n).smul_mem _ h)) ((Label.dim n).smul_mem _ i))
      ((Label.dim n).smul_mem _ (lQuarter_dim n _ i))

end LatticeCharacter

#print axioms LatticeCharacter.Root.four
#print axioms LatticeCharacter.eigen
#print axioms LatticeCharacter.resolve
#print axioms LatticeCharacter.project_dim
