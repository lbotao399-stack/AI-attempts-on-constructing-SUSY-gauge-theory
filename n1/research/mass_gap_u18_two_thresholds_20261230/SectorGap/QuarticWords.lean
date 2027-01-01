import SectorGap.QuarticCompare

/-! # Centering corrected words with the actual finite expectation -/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 GoT LatticeGap LatticeDag LatticeDag.Ordered
open LatticeDag.BoundsSplit
namespace SectorGap.LocalOrder.Quartic

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)

theorem supported (V : Label) :
    ((transform R 1).ren i N V).support = (R.ren i N V).support := by
  ext γ
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,coefficients]
  refine not_congr ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  have e := congrArg (adjust (-(1 * scale (tr.a N)))) h
  rw [undo,map_zero] at e
  exact e

theorem smeared (hn : 4 ≤ tr.size i N) {V : Label} (h : ∀ γ, R.ren i N V γ ∈ polyDim 12)
    (f : Test) :
    Compared (R.smear i N V f) ((transform R 1).smear i N V f) := by
  unfold Renormalization.smear Finsupp.sum
  simp only [supported,coefficients,one_mul]
  apply compared_sum
  intro x
  apply Compared.smul
  apply compared_sum
  intro γ
  apply Compared.smul
  exact local_field hn x (tr.a_pos N) (h γ)

theorem centered (hn : 4 ≤ tr.size i N) {V : Label} (h : ∀ γ, R.ren i N V γ ∈ polyDim 12)
    (f : Test) (U : Config (tr.size i N)) :
    fieldAO (transform R 1) i N V f U = R.field i N V f U := by
  obtain ⟨c,t⟩ := smeared R i N hn h f
  have m : meanO (transform R 1) i N V f =
      expect (tr.β i N) (tr.m i N) (R.smear i N V f) - c := by
    have e : (fun A => order ((transform R 1).smear i N V f A)) =
        (R.smear i N V f - c • (1 : Config (tr.size i N) → Obs (tr.size i N))) := funext t
    rw [meanO,e]
    exact expect_centred (Split.vac_ne tr i N) (Compact.good_smear R i N V f) c
  rw [fieldAO,Renormalization.field,t,m,map_sub,Algebra.algebraMap_eq_smul_one c,
    sub_sub_sub_cancel_right]

theorem correlations (hn : 4 ≤ tr.size i N) (w : Word)
    (h : ∀ p ∈ w, ∀ γ, R.ren i N p.1 γ ∈ polyDim 12) :
    LatticeGap.Xi.corrA R i N w = corrAO (transform R 1) i N w := by
  unfold LatticeGap.Xi.corrA corrAO
  apply congrArg
  funext U
  congr 1
  exact List.map_congr_left (fun p hp => (centered R i N hn (h p hp) p.2 U).symm)

theorem through_twelve (hn : 4 ≤ tr.size i N) (w : Word)
    (h : ∀ p ∈ w, p.1 ∈ Label.dim 12) :
    LatticeGap.Xi.corrA R i N w = corrAO (transform R 1) i N w :=
  correlations R i N hn w fun p hp γ =>
    polyDim_mono (Nat.sub_le 12 _) (R.ren_dim i N 12 _ (h p hp) γ)

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.supported
#print axioms SectorGap.LocalOrder.Quartic.smeared
#print axioms SectorGap.LocalOrder.Quartic.centered
#print axioms SectorGap.LocalOrder.Quartic.correlations
#print axioms SectorGap.LocalOrder.Quartic.through_twelve
