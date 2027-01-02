import ExactContacts.Jets

/-! # From a row identity to the integral of a product -/

noncomputable section
open LatticeGap LatticeDag LatticeDag.Ordered LatticeOpen GoT
open SectorGap.LocalOrder XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts

variable {tr : Trajectory} (R : Renormalization tr)

def LocalAgreement (i N : ℕ) (V : Label) : Prop :=
  ∀ (U : Config (tr.size i N)) (x : Site (tr.size i N)) (γ : List (Fin 4)),
    order (polyAt (tr.a N) U x (R.ren i N V γ)) =
      polyAt (tr.a N) U x (plainAt (tr.a N) (R.ren i N V γ)) +
        unitAt (tr.a N) (R.ren i N V γ) • (1 : Obs (tr.size i N))

theorem smeared_of_local {i N : ℕ} {V : Label} (f : Test) (U : Config (tr.size i N))
    (e : LocalAgreement R i N V) :
    order (R.smear i N V f U) = (ordinary R).smear i N V f U +
      algebraMap ℂ _ (num tr i N (unitJet R i N V) f) := by
  rw [plain_expand,jet_expand,Renormalization.smear]
  simp only [Finsupp.sum,map_sum,map_smul,e U,smul_add,Finset.sum_add_distrib,
    Algebra.algebraMap_eq_smul_one,Finset.sum_smul,mul_smul]

theorem subtracted_of_local {i N : ℕ} {V : Label} (f : Test) (U : Config (tr.size i N))
    (e : LocalAgreement R i N V) (z : ℂ) :
    (ordinary R).smear i N V f U - algebraMap ℂ _ (z - num tr i N (unitJet R i N V) f) =
      order (R.smear i N V f U) - algebraMap ℂ _ z := by
  rw [smeared_of_local R f U e,map_sub]
  abel

theorem allowed_local {i N : ℕ} {V : Label}
    (e : ∀ γ, R.ren i N V γ ∈ Wick.allowedSpace (tr.size i N)) :
    LocalAgreement R i N V :=
  fun U x γ => exact_site (tr.a_pos N) U x (e γ)

end ExactContacts
