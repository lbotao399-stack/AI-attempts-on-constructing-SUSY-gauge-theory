import SectorGap.MeanCoefficients
import LatticeDag.Witness.Corr

/-!
# The exact scalar is a site sum

The profile may be arbitrary. No support restriction, cutoff limit or
choice of a continuum field is needed. Every sum passes through the
finite AP expectation with its original denominator.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag
open LatticeDag.Compact LatticeDag.ChargeWitness

namespace SectorGap.SiteMean

variable {tr : Trajectory} (R : Renormalization tr)

theorem sum_rule (i N : ℕ) (V : Label) (f : GoT.Test) :
    expect (tr.β i N) (tr.m i N) (R.smear i N V f) =
      ∑ x, (tr.a N ^ 4 : ℂ) * (coeff R i N V).sum fun γ c =>
        profile γ f (tr.pos i N x) * c := by
  let B (x : Site (tr.size i N)) (γ : List (Fin 4)) (U : Config (tr.size i N)) :=
    polyAt (tr.a N) U x (R.ren i N V γ)
  let A (x : Site (tr.size i N)) (γ : List (Fin 4)) :=
    profile γ f (tr.pos i N x) • B x γ
  let C (x : Site (tr.size i N)) :=
    (tr.a N ^ 4 : ℂ) • ∑ γ ∈ (R.ren i N V).support, A x γ
  have good (x γ) : A x γ ∈ Good (tr.size i N) :=
    Submodule.smul_mem _ _ (good_poly _ _ _)
  have outer (x) : C x ∈ Good (tr.size i N) :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun γ _ => good x γ)
  have e : R.smear i N V f = ∑ x, C x := by
    funext U
    simp only [C,A,B,Finset.sum_apply,Pi.smul_apply,Renormalization.smear,Finsupp.sum]
  rw [e,expect_sum _ _ _ C outer]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold C
  rw [expect_smul,expect_sum _ _ _ (A x) (good x),
    Finsupp.sum_of_support_subset _ (supported R i N V) _ (by simp)]
  apply congrArg ((tr.a N ^ 4 : ℂ) * ·)
  refine Finset.sum_congr rfl fun γ _ => ?_
  unfold A
  rw [expect_smul]
  exact congrArg (profile γ f (tr.pos i N x) * ·) (coefficient_site R i N V γ x)

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.sum_rule
