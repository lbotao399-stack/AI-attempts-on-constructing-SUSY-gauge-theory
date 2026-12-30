import XuGap.CommonBoundsInput
import XuGap.CommonCoefficients

/-!
# Smearing and centering on the original finite regulator

Each derivative profile acts on the given Schwartz test. The
renormalization linear map may have label-dependent finite support.
-/

noncomputable section
open LatticeGap GoT XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.CommonOS

theorem profile_sub (γ : List (Fin 4)) (f g : Test) :
    profile γ (f-g) = profile γ f - profile γ g := by
  induction γ with
  | nil => rfl
  | cons μ γ ih =>
    unfold profile at ih ⊢
    simp only [List.foldr_cons, ih, map_sub]

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
    (V W : Label) (f g : Test)

theorem smear_expansion : Expansion (R.smear i N V f) := by
  unfold Renormalization.smear
  refine Expansion.sum Finset.univ (fun x U => (tr.a N ^ 4 : ℂ) •
    (R.ren i N V).sum (fun γ P => profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P)) ?_
  intro x
  apply Expansion.scale
  exact Expansion.sum _ (fun γ U =>
    profile γ f (tr.pos i N x) • polyAt (tr.a N) U x (R.ren i N V γ))
    (fun γ => (poly_expansion _ _ _).scale _)

theorem field_expansion : Expansion (R.field i N V f) :=
  (smear_expansion R i N V f).minus (Expansion.const _)

variable (U : Config (tr.size i N))

theorem smear_sub :
    R.smear i N V (f-g) U = R.smear i N V f U - R.smear i N V g U := by
  simp only [Renormalization.smear, profile_sub, SchwartzMap.sub_apply, sub_smul,
    Finsupp.sum, Finset.sum_sub_distrib, smul_sub]

theorem smear_add :
    R.smear i N (V+W) f U = R.smear i N V f U + R.smear i N W f U := by
  simp only [Renormalization.smear,map_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_add_index' (h := fun γ P =>
    profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P)
    (by simp) (by simp [smul_add]),smul_add]

theorem smear_smul (c : ℂ) :
    R.smear i N (c • V) f U = c • R.smear i N V f U := by
  simp only [Renormalization.smear,map_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_smul_index' (h := fun γ P =>
    profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P) (by simp),
    smul_comm c]
  simp only [Finsupp.sum,map_smul,Finset.smul_sum,smul_comm c]

#print axioms XuGap.CommonOS.profile_sub
#print axioms XuGap.CommonOS.smear_expansion
#print axioms XuGap.CommonOS.field_expansion
#print axioms XuGap.CommonOS.smear_sub
#print axioms XuGap.CommonOS.smear_add
#print axioms XuGap.CommonOS.smear_smul

end XuGap.CommonOS
