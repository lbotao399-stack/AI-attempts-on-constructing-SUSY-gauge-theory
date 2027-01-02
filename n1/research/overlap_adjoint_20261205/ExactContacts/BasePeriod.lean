import ExactContacts.Radii

/-!
# Counting the base pairs at a fixed physical separation

The lower comparison uses one central lift in each variable.
The upper comparison counts all sixteen times sixteen sheets.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Marked

variable {P : Programme} (X : Auxiliary P) (i N : ℕ)

def siteWeight (x y : Site (X.size N)) : ℝ :=
  (X.Z i N * P.tr.a N)^2 * edge (P.tr.β i N) x y /
    (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re

theorem site_nonneg (x y : Site (X.size N)) : 0 ≤ siteWeight X i N x y :=
  div_nonneg (mul_nonneg (scale_pos X i N).le
    (edge_nonneg (X.lattice N) _ _ _)) (MagneticVacuum.original_pos X i N).le

def awayMass (r : ℝ) : ℝ :=
  ∑ x, ∑ y, if r ≤ radius x y then siteWeight X i N x y else 0

theorem away_nonneg (r : ℝ) : 0 ≤ awayMass X i N r := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split
  · exact site_nonneg _ _ _ _ _
  exact le_rfl

def onSheets (K : Set (E4 × E4)) (x y : Site (X.size N)) (s t : Sheet) :=
  K.indicator (fun _ => siteWeight X i N x y)
    (locations X N (copySite x s,copySite y t))

theorem onSheets_nonneg (K : Set (E4 × E4)) (x y : Site (X.size N)) (s t : Sheet) :
    0 ≤ onSheets X i N K x y s t :=
  Set.indicator_nonneg (fun _ _ => site_nonneg _ _ _ _ _) _

theorem over_sheets (K : Set (E4 × E4)) :
    localMass X i N K =
      ∑ x, ∑ y, ∑ s, ∑ t, onSheets X i N K x y s t := by
  unfold localMass Pairs
  let e := sheets (X.size N)
  rw [← (Equiv.prodCongr e e).sum_comp,Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type (fun z => ∑ w, K.indicator
    (fun _ => atom X i N ((Equiv.prodCongr e e) (z,w)))
      (locations X N ((Equiv.prodCongr e e) (z,w))))]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs =>
    arg 2
    ext s
    rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => ?_
  change K.indicator (fun _ => atom X i N (copySite x s,copySite y t)) _ = _
  simp only [atom,fold_copy]
  rfl

theorem band_lower (r : ℝ) :
    awayMass X i N r ≤ localMass X i N (interiorBand X.d r) := by
  rw [over_sheets]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have p := onSheets_nonneg X i N (interiorBand X.d r) x y
  have q (s) (_ : s ∈ Finset.univ) : 0 ≤
      ∑ t, onSheets X i N (interiorBand X.d r) x y s t :=
    Finset.sum_nonneg fun t _ => p s t
  split
  · next a =>
      obtain ⟨s,t,h⟩ := central_pair X N x y a
      refine le_trans ?_ (Finset.single_le_sum q (Finset.mem_univ s))
      refine le_trans ?_ (Finset.single_le_sum (fun t _ => p s t) (Finset.mem_univ t))
      rw [onSheets,Set.indicator_of_mem h]
  exact Finset.sum_nonneg q

end ExactContacts.Marked
