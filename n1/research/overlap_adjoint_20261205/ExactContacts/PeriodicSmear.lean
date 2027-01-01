import ExactContacts.Periodic
import ExactContacts.Grids
import LatticeMove.Smear

/-!
# Equality with the unit coefficient on A for the entire magnetic chart

Each derivative of the test has support inside the same open cube.
Consequently the two finite sums giving the unit term agree literally,
without an integral approximation or a distributional limit.
-/

noncomputable section
open Filter GoT LatticeGap LatticeDag.Ordered LatticeOpen XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Box

variable {tr : Trajectory} (b : Box tr) (R : Renormalization tr)
  (i N : ℕ) (V : Label) (f : Test)

def smear (U : Config (b.lattice N).n) : Obs (b.lattice N).n :=
  ∑ y, (tr.a N ^ 4 : ℂ) • (R.ren i N V).sum fun γ P =>
    profile γ f (Cover.point (tr.a N) y) • Magnetic.polyAt (tr.a N) U y P

def number : ℂ :=
  ∑ y : Site (2*(b.lattice N).n), (tr.a N ^ 4 : ℂ) *
    (unitJet R i N V).sum fun γ z => profile γ f (Cover.point (tr.a N) y) * z

theorem number_eq (h : 2*b.d ≤ tr.side i) (p : ∀ x ∈ tsupport f, ∀ μ, |x μ| < b.d) :
    b.number R i N V f = num tr i N (unitJet R i N V) f := by
  refine Cover.sums b h N (fun x => (tr.a N ^ 4 : ℂ) *
    (unitJet R i N V).sum fun γ z => profile γ f x * z) (fun x t => p x ?_)
  by_contra e
  apply t
  simp [Finsupp.sum,LatticeMove.profile_zero e]

theorem number_expand : b.number R i N V f =
    ∑ y : Site (2*(b.lattice N).n), (tr.a N ^ 4 : ℂ) * ∑ γ ∈ (R.ren i N V).support,
      profile γ f (Cover.point (tr.a N) y) * unitAt (tr.a N) (R.ren i N V γ) := by
  unfold number
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.sum_of_support_subset _ (jet_subset R i N V) _ (by simp)]
  rfl

theorem ordinary_expand (U : Config (b.lattice N).n) :
    b.smear (ordinary R) i N V f U =
      ∑ y, (tr.a N ^ 4 : ℂ) • ∑ γ ∈ (R.ren i N V).support,
        profile γ f (Cover.point (tr.a N) y) •
          Magnetic.polyAt (tr.a N) U y (plainAt (tr.a N) (R.ren i N V γ)) := by
  unfold smear
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.sum_of_support_subset _ (plain_subset R i N V) _ (by simp)]
  simp only [ordinary_row]

theorem ordered_smear (U : Config (b.lattice N).n)
    (q : ∀ γ, screen (b.lattice N).n (R.ren i N V γ) = R.ren i N V γ) :
    order (b.smear R i N V f U) = b.smear (ordinary R) i N V f U +
      algebraMap ℂ _ (b.number R i N V f) := by
  rw [ordinary_expand,number_expand,smear]
  have e := fun y γ => Cover.periodic_site (b.lattice N).even U y (tr.a_pos N) (q γ)
  simp only [Finsupp.sum,map_sum,map_smul,e,smul_add,Finset.sum_add_distrib,
    Algebra.algebraMap_eq_smul_one,Finset.sum_smul,mul_smul]

theorem centered (z : ℕ → ℕ → Label → Test → ℂ) (U : Config (b.lattice N).n)
    (q : ∀ γ, screen (b.lattice N).n (R.ren i N V γ) = R.ren i N V γ)
    (h : 2*b.d ≤ tr.side i) (p : ∀ x ∈ tsupport f, ∀ μ, |x μ| < b.d) :
    b.smear (ordinary R) i N V f U - algebraMap ℂ _ (z i N V f) =
      order (b.smear R i N V f U) - algebraMap ℂ _ (orderedScalar (ordinary R) z i N V f) := by
  rw [ordered_smear b R i N V f U q,number_eq b R i N V f h p,orderedScalar,
    transform_ordinary,map_add]
  abel

end ExactContacts.Box
