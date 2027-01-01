import TargetContactJets.Numbers

/-! The signed missing band in (16) uses one coefficient for each base list and degree, including on both sides of a negative order. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
theorem homogeneous_block (u : Data d) (i : ι) (k : ℕ) :
    RegularFactor k (block u i k) := by
  refine add_terms (k:=k) Finset.univ
    (fun a p => productAt p a * u ⟨i,k,a⟩) (fun a _ => ?_)
  refine ⟨(homogeneous_product a).1.mul contDiff_const,?_⟩
  intro s p
  have h : productAt (s • p) a = productAt p a * (s:ℂ)^k :=
    (homogeneous_product a).2 s p
  dsimp only
  rw [h]
  ring

theorem cut_bounded (u : Data d) (i : ι) (h : ℤ) : Numerical h (cut u i h) :=
  ⟨block u i,homogeneous_block u i,fun _ => rfl⟩

def missing (u : Data d) (i : ι) (h : ℤ) (j : ℕ) (p : Chart (4*d i)) :=
  ∑ k ∈ Finset.Ico (h+1).toNat (h+2*(j:ℤ)+1).toNat, block u i k p

theorem band (u : Data d) (i : ι) (h : ℤ) (j : ℕ) (p : Chart (4*d i)) :
    cut u i (h+2*(j:ℤ)) p - cut u i h p = missing u i h j p := by
  unfold cut through missing
  rw [Finset.sum_Ico_eq_sub _ (show (h+1).toNat ≤ (h+2*(j:ℤ)+1).toNat by omega)]

theorem signed_loss (u : Data d) (i : ι) (h : ℤ) (j : ℕ) (p : Chart (4*d i)) :
    -(cut u i (h+2*(j:ℤ)) p - cut u i h p) =
     ∑ k ∈ Finset.Ico (h+1).toNat (h+2*(j:ℤ)+1).toNat, -block u i k p := by
  rw [band,missing,Finset.sum_neg_distrib]

theorem mem_band (h : ℤ) (j k : ℕ) :
    k ∈ Finset.Ico (h+1).toNat (h+2*(j:ℤ)+1).toNat ↔
      h < k ∧ (k:ℤ) ≤ h+2*(j:ℤ) := by
  rw [Finset.mem_Ico]; omega

end
end TargetContactJets

#print axioms TargetContactJets.homogeneous_block
#print axioms TargetContactJets.cut_bounded
#print axioms TargetContactJets.missing
#print axioms TargetContactJets.band
#print axioms TargetContactJets.signed_loss
#print axioms TargetContactJets.mem_band
