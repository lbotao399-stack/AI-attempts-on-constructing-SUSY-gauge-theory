import SelectedSector.ScalarSmear
import LatticeDag.Scalar

/-! The uniform ordered-field bridge with no loss of derivatives or
growth in word length. Only the label restriction is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Ordered GoT
open ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit
variable {tr : Trajectory}

theorem contact_bridge_of_space (R : Renormalization tr)
    (z : ℕ → ℕ → Label → Test → ℂ) {G : Set Label} {m : ℕ}
    (hg : ∀ V ∈ G, V ∈ Label.dim m)
    (hs : ∀ i, ∀ᶠ N in atTop, polyDim m ≤ contactSpace (tr.size i N) (tr.a N)) :
    ContactIsLower G R z R (z - scalarContact R) := by
  refine ⟨fun _ => 0,Eventually.of_forall fun i 𝓥 k δ M η h𝓥 _ hη => ?_⟩
  filter_upwards [hs i] with N hN w hw
  rw [wordO_scalar R z hN w (fun p hp => hg _ (h𝓥 _ (hw.label p hp))),sub_self,norm_zero]
  exact hη.le

theorem contact_bridge_nine (R : Renormalization tr)
    (z : ℕ → ℕ → Label → Test → ℂ) {G : Set Label}
    (hg : ∀ V ∈ G, V ∈ Label.dim 9) :
    ContactIsLower G R z R (z - scalarContact R) :=
  contact_bridge_of_space R z hg fun i => Eventually.of_forall fun N =>
    contactSpace_nine (tr.lattice i N).lower (tr.a N)

theorem both_masses_nine (R : Renormalization tr) (D : Notes tr) :
    ContactIsLower (D.G ∩ ↑(Label.dim 9)) R (tiedScalar R D) R
      (tiedScalar R D - scalarContact R) ∧
    ContactIsLower (tr := massless tr) (D.G ∩ ↑(Label.dim 9)) D.R D.z D.R
      (D.z - scalarContact D.R) :=
  ⟨contact_bridge_nine _ _ (fun _ h => h.2),contact_bridge_nine _ _ (fun _ h => h.2)⟩

theorem single_mass_nine (R : Renormalization tr) (D : Notes tr)
    {i N : ℕ} (hv : vac tr i N ≠ 0) {V : Label} (hV : V ∈ Label.dim 9) (f : Test) :
    wordO R (tiedScalar R D - scalarContact R) i N [(V,f)] =
      wordO D.R (D.z - scalarContact D.R) i N [(V,f)] := by
  have h : ∀ p ∈ ([(V,f)] : BoundsSplit.Word), p.1 ∈ Label.dim 9 := by simpa using hV
  rw [wordO_scalar R _ (contactSpace_nine (tr.lattice i N).lower (tr.a N)) _ h,
      wordO_scalar D.R _ (contactSpace_nine (tr.lattice i N).lower (tr.a N)) _ h,
      tiedScalar_single R D hv]

#print axioms XuGap.SelectedSector.contact_bridge_of_space
#print axioms XuGap.SelectedSector.contact_bridge_nine
#print axioms XuGap.SelectedSector.both_masses_nine
#print axioms XuGap.SelectedSector.single_mass_nine
end XuGap.SelectedSector
