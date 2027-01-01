import ExactContacts.JetAverage

/-!
# No change to any differential test on a sorted table

All permutations of a fixed list contribute their actual
multiplicities once. The statement applies to the full finite
linear evaluation, including scalar and non-scalar insertions.
-/

noncomputable section
open LatticeGap
namespace ExactContacts.Jet

def Sorted (F : Rows) : Prop := ∀ γ ∈ F.support, sort γ = γ

variable {W : Type} [AddCommMonoid W] [Module ℂ W] (A : Directions → Raw →ₗ[ℂ] W)
  (a : ∀ γ δ, γ.Perm δ → A γ = A δ)

theorem spread_support (γ : Directions) (P : Raw) :
    (spread (Finsupp.single γ P)).support ⊆ orbit γ := by
  intro δ h
  by_contra e
  apply Finsupp.mem_support_iff.mp h
  have b : γ ≠ sort δ := by
    rintro rfl
    exact e (member.mpr (perm δ).symm)
  rw [spread_apply,Finsupp.single_eq_of_ne b,smul_zero]

include a

theorem read_single {γ : Directions} (h : sort γ = γ) (P : Raw) :
    (Finsupp.lsum ℂ A) (spread (Finsupp.single γ P)) = A γ P := by
  rw [Finsupp.lsum_apply,Finsupp.sum_of_support_subset _ (spread_support γ P) _
    (fun _ _ => map_zero _)]
  calc
    _ = ∑ _δ ∈ orbit γ, share γ • A γ P := by
      refine Finset.sum_congr rfl fun δ t => ?_
      have p := member.mp t
      rw [a δ γ p,spread_apply,share_perm p,sort_eq p,h,Finsupp.single_eq_same,map_smul]
    _ = _ := by
      rw [← Finset.sum_smul,Finset.sum_const,total_share,one_smul]

theorem read_spread {F : Rows} (h : Sorted F) :
    Finsupp.lsum ℂ A (spread F) = Finsupp.lsum ℂ A F := by
  calc
    _ = Finsupp.lsum ℂ A (spread (F.sum Finsupp.single)) := by rw [Finsupp.sum_single]
    _ = _ := by
      rw [Finsupp.lsum_apply ℂ A F]
      unfold Finsupp.sum
      rw [map_sum,map_sum]
      exact Finset.sum_congr rfl fun γ u => read_single A a (h γ u) (F γ)

end ExactContacts.Jet
