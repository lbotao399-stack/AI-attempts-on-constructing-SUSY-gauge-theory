import BoundaryWords.ExactCoefficients
import LatticeDag.Witness.Corr

/-! The averaged number built from these site values is the exact ordered mean at every spacing, for every test profile. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i N : ℕ} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}
open LatticeDag.Symmetry
variable {tr : Trajectory} {a β m : ℝ} {x y : Site n} {P Q : Raw}
variable {D : Notes tr} {V : Label} {z : Constants}
variable {R : Renormalization tr} {M : ℕ → ℝ}
variable {γ : List (Fin 4)} {r : ℕ}
open LatticeDag.ChargeWitness

def atSite (R : Renormalization tr) (i N : ℕ) (V : Label) (φ : Test) (x : Site (tr.size i N)) :=
  (tr.a N ^ 4 : ℂ) • ((R.ren i N V).sum fun γ P =>
    profile γ φ (tr.pos i N x) • (fun U => order (polyAt (tr.a N) U x P)))

theorem site_regular (R : Renormalization tr) (i N : ℕ) (V : Label) (φ : Test)
    (x : Site (tr.size i N)) : atSite R i N V φ x ∈ Good (tr.size i N) :=
  (Good _).smul_mem _ ((Good _).sum_mem fun _ _ =>
    (Good _).smul_mem _ (good_order (good_poly _ _ _)))

theorem site_value (R : Renormalization tr) (i N : ℕ) (V : Label) (φ : Test)
    (x : Site (tr.size i N)) :
    expect (tr.β i N) (tr.m i N) (atSite R i N V φ x) =
      (tr.a N ^ 4 : ℂ) * (exactNumbers R i N V).sum fun γ c => profile γ φ (tr.pos i N x) * c := by
  rw [atSite,expect_smul,Finsupp.sum_of_support_subset _ (numbers_support R i N V)
    _ (by intros; simp)]
  unfold Finsupp.sum
  rw [expect_sum _ _ _ _ (fun _ => (Good _).smul_mem _ (good_order (good_poly _ _ _)))]
  congr 1
  exact Finset.sum_congr rfl fun γ _ => by rw [expect_smul,numbers_at _ _ _ _ _ x]; rfl

theorem exact_mean (R : Renormalization tr) (i N : ℕ) (V : Label) (φ : Test) :
    meanO R i N V φ = averagedNumber tr i N (exactNumbers R i N V) φ := by
  have q : (fun U => order (R.smear i N V φ U)) = ∑ x, atSite R i N V φ x := by
    funext U
    simp only [Renormalization.smear,atSite,Finset.sum_apply,Finsupp.sum,Pi.smul_apply,
      map_sum,map_smul]
  rw [meanO,q,expect_sum _ _ _ _ (site_regular _ _ _ _ _)]
  exact Finset.sum_congr rfl fun x _ => site_value _ _ _ _ _ x

#print axioms BoundaryWords.atSite
#print axioms BoundaryWords.site_regular
#print axioms BoundaryWords.site_value
#print axioms BoundaryWords.exact_mean

end BoundaryWords
end
