import YM.CF.Moto.Thistle
import YM.CF.DPress.Gate.Trust
import YM.CF.Bloom.Kale

noncomputable section
namespace YM.CF.Py.Rate
open Finset Matrix Filter Lattice RG SU Fock Skye Scree
open Haro Beau Pastry Tap Sour.BondL
variable {n:Side}

/-- All scalar corrections are invisible to the literal original kinetic
opposite-letter read, without assuming the scalar interaction itself is zero. -/
theorem scalar_mint (F:RegBudget n) (S:Finset (Hub n)) (k:ℕ) (M:Tulip.Male)
    (h:∀ X:Hub n, ∃ z:ℂ, F X 1=hollow z) : mintv S k M F := by
  have e:StackL F S=0 := by
    unfold StackL
    refine Finset.sum_eq_zero fun X _=>?_
    obtain ⟨z,hz⟩:=h X
    rw [hz]
    exact Moto.hol_l z
  have e0:StackL (0:RegBudget n) S=0 := by
    unfold StackL
    refine Finset.sum_eq_zero fun X _=>?_
    change orbitPH (0:Cipher n)=0
    rw [show (0:Cipher n)=hollow (0:ℂ) from by ext; simp [hollow]]
    exact Moto.hol_l _
  unfold mintv
  rw [e,←e0]
  exact Py.Kay.mint_zero S k M

/- Scalar source relevant jet extraction. The attached physical source uses
the exact signed residual and f(trace-gap) zero Hessian. -/
theorem scalar_ionic (p:BudgetPoint) (L:ℕ) (f:Hub n→Pane n→ℂ)
    (hv:∀ X,f X 1=0)
    (hh:∀ X x y, iteratedFDeriv ℝ 2 (f X ∘ increment 1) 0 ![x,y]=0) :
    Ionic p L (fun X V=> hollow (f X V)) := by
  intro X _ _
  change pot (n:=n) ∅ (hollow (f X 1))=0 ∧ _
  have e : pot (n:=n) ∅ ∘ (fun V:Pane n=>hollow (f X V)) ∘ increment 1 =
      f X ∘ increment 1 := by
    funext V
    exact hullB _
  refine ⟨(hullB _).trans (hv X),fun x y _ _=>?_⟩
  rw [e]
  exact hh X x y

#print axioms scalar_mint
#print axioms scalar_ionic
end YM.CF.Py.Rate
end
