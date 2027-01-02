import ExactContacts.Resolution
import LatticeOpen.Scalar

/-!
# Exact inversion including the numerical test jets

The unit coefficient of every contracted row is independent of the
base site. The scalar is therefore in precisely the class used in
LatticeOpen, including when the support of the cleaned polynomial shrinks.
-/

noncomputable section
open LatticeGap LatticeDag LatticeDag.Ordered LatticeOpen GoT
open SectorGap.LocalOrder XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts

variable {tr : Trajectory} (R : Renormalization tr)

theorem ordinary_transform : ordinary (Wick.transform R) = R := by
  apply eq_ren
  intro i N V γ
  obtain ⟨k,h⟩ := OneMap.exists_dim V
  rw [ordinary_row,Wick.coefficients]
  exact plain_convert (tr.a_pos N) (R.ren_dim i N k V h γ).1

theorem transform_ordinary : Wick.transform (ordinary R) = R := by
  apply eq_ren
  intro i N V γ
  obtain ⟨k,h⟩ := OneMap.exists_dim V
  rw [Wick.coefficients,ordinary_row]
  exact convert_plain (tr.a_pos N) (R.ren_dim i N k V h γ).1

def unitJet (i N : ℕ) : Label →ₗ[ℂ] (List (Fin 4) →₀ ℂ) :=
  (Finsupp.mapRange.linearMap (unitAt (tr.a N))).comp (R.ren i N)

theorem jet_row (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    unitJet R i N V γ = unitAt (tr.a N) (R.ren i N V γ) := rfl

theorem jet_subset (i N : ℕ) (V : Label) :
    (unitJet R i N V).support ⊆ (R.ren i N V).support := by
  intro γ h
  rw [Finsupp.mem_support_iff,jet_row] at h
  exact Finsupp.mem_support_iff.mpr fun e => h (by rw [e,map_zero])

theorem plain_subset (i N : ℕ) (V : Label) :
    ((ordinary R).ren i N V).support ⊆ (R.ren i N V).support := by
  intro γ h
  rw [Finsupp.mem_support_iff,ordinary_row] at h
  exact Finsupp.mem_support_iff.mpr fun e => h (by rw [e,map_zero])

theorem jet_expand (i N : ℕ) (V : Label) (f : Test) :
    num tr i N (unitJet R i N V) f =
      ∑ x, (tr.a N ^ 4 : ℂ) * ∑ γ ∈ (R.ren i N V).support,
        profile γ f (tr.pos i N x) * unitAt (tr.a N) (R.ren i N V γ) := by
  unfold num
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_of_support_subset _ (jet_subset R i N V) _ (by simp)]
  rfl

theorem plain_expand (i N : ℕ) (V : Label) (f : Test) (U : Config (tr.size i N)) :
    (ordinary R).smear i N V f U =
      ∑ x, (tr.a N ^ 4 : ℂ) • ∑ γ ∈ (R.ren i N V).support,
        profile γ f (tr.pos i N x) • polyAt (tr.a N) U x (plainAt (tr.a N) (R.ren i N V γ)) := by
  unfold Renormalization.smear
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_of_support_subset _ (plain_subset R i N V) _ (by simp)]
  simp only [ordinary_row]

end ExactContacts
