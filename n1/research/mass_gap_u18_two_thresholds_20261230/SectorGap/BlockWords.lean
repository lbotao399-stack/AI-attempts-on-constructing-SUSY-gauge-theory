import SectorGap.BlockPrices
import SectorGap.QuarticWords

/-!
# Centered correlations in the two prescriptions at all weights

Only the scalar part of a contracted input was removed. It cancels
against the true expectation of that field. The product is taken
after each field has been ordered, as in the source definition.
-/

noncomputable section
open GoT XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag LatticeDag.Ordered
open LatticeDag.BoundsSplit
open SectorGap.LocalOrder.Quartic (Compared compared_sum)
namespace SectorGap.LocalOrder.Wick

theorem local_field {n : ℕ} [NeZero n] (x : Site n) {a : ℝ} (ha : 0 < a)
    {P : Raw} (h : P ∈ allowedSpace n) :
    Compared (fun U => polyAt a U x P) (fun U => polyAt a U x (convertAt a P)) := by
  refine ⟨constant (correct (scaleBy a (-1) P)),fun U => ?_⟩
  dsimp only
  rw [poly_units,convert_apply,scaleBy_inv ha,clean_apply,map_sub,map_smul,map_one,
    map_sub,map_smul,empty,correct_site U x _ (scaleBy_allowed ha _ h),poly_units]

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)

theorem subset (V : Label) : ((transform R).ren i N V).support ⊆ (R.ren i N V).support := by
  intro γ h
  rw [Finsupp.mem_support_iff,coefficients] at h
  exact Finsupp.mem_support_iff.mpr fun e => h (by rw [e,map_zero])

theorem smear_expand (V : Label) (f : Test) (U : Config (tr.size i N)) :
    (transform R).smear i N V f U =
      ∑ x, (tr.a N ^ 4 : ℂ) • ∑ γ ∈ (R.ren i N V).support,
        profile γ f (tr.pos i N x) • polyAt (tr.a N) U x (convertAt (tr.a N) (R.ren i N V γ)) := by
  unfold Renormalization.smear
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_of_support_subset _ (subset R i N V) _ (by simp)]
  simp only [coefficients]

theorem smeared {V : Label} (h : ∀ γ, R.ren i N V γ ∈ allowedSpace (tr.size i N))
    (f : Test) : Compared (R.smear i N V f) ((transform R).smear i N V f) := by
  change Compared (fun U => R.smear i N V f U) (fun U => (transform R).smear i N V f U)
  simp_rw [smear_expand]
  unfold Renormalization.smear Finsupp.sum
  apply compared_sum
  intro x
  apply Compared.smul
  apply compared_sum
  intro γ
  apply Compared.smul
  exact local_field x (tr.a_pos N) (h γ)

theorem centered {V : Label} (h : ∀ γ, R.ren i N V γ ∈ allowedSpace (tr.size i N))
    (f : Test) (U : Config (tr.size i N)) :
    fieldAO (transform R) i N V f U = R.field i N V f U := by
  obtain ⟨c,t⟩ := smeared R i N h f
  have m : meanO (transform R) i N V f =
      expect (tr.β i N) (tr.m i N) (R.smear i N V f) - c := by
    have e : (fun A => order ((transform R).smear i N V f A)) =
        (R.smear i N V f - c • (1 : Config (tr.size i N) → Obs (tr.size i N))) := funext t
    rw [meanO,e]
    exact expect_centred (Split.vac_ne tr i N) (Compact.good_smear R i N V f) c
  rw [fieldAO,Renormalization.field,t,m,map_sub,Algebra.algebraMap_eq_smul_one c,
    sub_sub_sub_cancel_right]

theorem correlations (w : Word) (h : ∀ p ∈ w, ∀ γ, R.ren i N p.1 γ ∈ allowedSpace (tr.size i N)) :
    LatticeGap.Xi.corrA R i N w = corrAO (transform R) i N w := by
  unfold LatticeGap.Xi.corrA corrAO
  apply congrArg
  funext U
  congr 1
  exact List.map_congr_left (fun p hp => (centered R i N (h p hp) p.2 U).symm)

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.local_field
#print axioms SectorGap.LocalOrder.Wick.smear_expand
#print axioms SectorGap.LocalOrder.Wick.smeared
#print axioms SectorGap.LocalOrder.Wick.centered
#print axioms SectorGap.LocalOrder.Wick.correlations
