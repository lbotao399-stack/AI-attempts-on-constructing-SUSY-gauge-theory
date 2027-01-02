import SelectedSector.ContactSpace

/-! Evaluate the contact at identity links and zero generators.
On the specified subspace this single linear scalar is the entire
contact at every link configuration. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Ordered GoT
open ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

def constantObs (n : ℕ) : Obs n →ₐ[ℂ] ℂ :=
  FreeAlgebra.lift ℂ (fun _ => 0)

theorem contactSpace_read {a : ℝ} {P : Raw} (h : P ∈ contactSpace n a)
    (U : Config n) (x : Site n) :
    contacts n (polyAt a U x P) =
      constantObs n (contacts n (polyAt a (fun _ => 1 : Config n) x P)) • (1 : Obs n) := by
  obtain ⟨c,hc⟩ := h
  rw [hc U x,hc _ x,map_smul,map_one,smul_eq_mul,mul_one]

variable {tr : Trajectory}

def scalarContact (R : Renormalization tr) (i N : ℕ) (V : Label) (f : Test) : ℂ :=
  constantObs (tr.size i N) (contacts (tr.size i N) (R.smear i N V f (fun _ => 1)))

theorem contact_smear (R : Renormalization tr) {i N m : ℕ}
    (hs : polyDim m ≤ contactSpace (tr.size i N) (tr.a N))
    {V : Label} (hV : V ∈ Label.dim m) (f : Test) (U : Config (tr.size i N)) :
    contacts (tr.size i N) (R.smear i N V f U) =
      algebraMap ℂ _ (scalarContact R i N V f) := by
  rw [scalarContact,Algebra.algebraMap_eq_smul_one]
  simp only [Renormalization.smear,Finsupp.sum,map_sum,map_smul,Finset.sum_smul,smul_eq_mul,mul_smul]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.sum_congr rfl
  intro γ _
  have hp := hs (LatticeGap.polyDim_mono (Nat.sub_le m _) (R.ren_dim i N m V hV γ))
  rw [contactSpace_read hp U x]

theorem ordered_field (R : Renormalization tr) {i N m : ℕ}
    (hs : polyDim m ≤ contactSpace (tr.size i N) (tr.a N))
    {V : Label} (hV : V ∈ Label.dim m) (f : Test) (z : ℂ) (U : Config (tr.size i N)) :
    LatticeDag.Ordered.order (R.smear i N V f U) -
      algebraMap ℂ _ (z - scalarContact R i N V f) =
    R.smear i N V f U - algebraMap ℂ _ z := by
  rw [map_sub,← contact_smear R hs hV f U,contacts_apply]
  abel

theorem wordO_scalar (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) {i N m : ℕ}
    (hs : polyDim m ≤ contactSpace (tr.size i N) (tr.a N))
    (w : BoundsSplit.Word) (hw : ∀ p ∈ w, p.1 ∈ Label.dim m) :
    wordO R (z - scalarContact R) i N w = BoundsSplit.wordVal R z i N w := by
  unfold wordO BoundsSplit.wordVal BoundsSplit.wordObs
  apply congrArg (LatticeGap.expect _ _)
  funext U
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  exact ordered_field R hs (hw p hp) p.2 (z i N p.1 p.2) U

#print axioms XuGap.SelectedSector.constantObs
#print axioms XuGap.SelectedSector.contactSpace_read
#print axioms XuGap.SelectedSector.scalarContact
#print axioms XuGap.SelectedSector.contact_smear
#print axioms XuGap.SelectedSector.ordered_field
#print axioms XuGap.SelectedSector.wordO_scalar
end XuGap.SelectedSector
