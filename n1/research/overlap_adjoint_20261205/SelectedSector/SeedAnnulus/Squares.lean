import SeedJets.Actual

/-! The unweighted physical fine and noise squares include the same pulled coarse carry as the affine rows. The compact curvature leaves an exact positive quartic. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851
  ActualPhysicalRowPointwisePrice851 ActualPhysicalRowsBuild851
  ActualNativeCurvatureChord851 ActualOwnerEnergyBinding851 ActualCompulsoryOwnerFinal851
open scoped Matrix
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    (D : Rows F B C K)

def shift (i : InputRow F B) := eAll D i - pull D i

omit [Fintype B] [Fintype K] [DecidableEq C] in
theorem fine_exact (hc : 0 ≤ X.cd) (p : F)
    (h : chord (X.fineGroup p) ≤ X.t) (hr : X.eval.mask p = true) :
    fineEnergy X.eval p =
      (∑ i : Fin 2, ∑ a : Fin 3, (shift X.eval (.inl (p,i,a)))^2/2) +
        X.cd*chord (X.fineGroup p)^4/8 := by
  rw [evalFineRow X p hc,clipped,if_pos h,directQuadraticGap,hr,retainedSecondarySquare,
    Real.sq_sqrt hc,Fin.sum_univ_two]
  simp only [shift,eAll,Sum.elim_inl,← Finset.sum_div]
  rw [add_right_comm]
  rfl

omit [Fintype B] [Fintype K] [DecidableEq C] in
theorem noise_exact (hk : 0 ≤ X.κ) (b : B) :
    noiseEnergy X.eval b = (∑ a : Fin 3, (shift X.eval (.inr (b,a)))^2/2) +
      X.κ*chord (X.noiseGroup b)^4/8 := by
  rw [evalNoiseRow X b hk,directQuadraticGap,Real.sq_sqrt hk,← Finset.sum_div]
  rfl

omit [Fintype B] [Fintype K] [DecidableEq C] in
theorem coarse_exact (hc : 0 ≤ X.cdc) (q : C) (h : chord (X.coarseGroup q) ≤ X.tc) :
    coarseEnergy X.eval q = -X.cdc*chord (X.coarseGroup q)^4/8 := by
  rw [evalCoarseRow X q hc,physicalCoarseSmall _ _ _ _ h,Real.sq_sqrt hc]

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.shift
#print axioms XuGap.SeedAnnulus.fine_exact
#print axioms XuGap.SeedAnnulus.noise_exact
#print axioms XuGap.SeedAnnulus.coarse_exact
