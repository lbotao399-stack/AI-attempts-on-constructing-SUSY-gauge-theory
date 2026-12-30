import XuGap.CommonWords
import XuGap.CommonSmear

/-!
# Exact identities for the centered insertions

Take the mean of each smeared field in the very same finite
experiment. All identities hold before taking limits.
-/

noncomputable section
open LatticeGap GoT XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.CommonOS

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
    (V W : Label) (f g : Test) (U : Config (tr.size i N))

theorem field_sub :
    R.field i N V (f-g) U = R.field i N V f U - R.field i N V g U := by
  have h : R.smear i N V (f-g) = fun z => R.smear i N V f z - R.smear i N V g z :=
    funext (smear_sub R i N V f g)
  rw [Renormalization.field,h,read_sub _ _ (smear_expansion _ _ _ _ _) (smear_expansion _ _ _ _ _),
    map_sub,Renormalization.field,Renormalization.field]
  abel_nf
  simp only [add_assoc]

theorem field_add :
    R.field i N (V+W) f U = R.field i N V f U + R.field i N W f U := by
  have h : R.smear i N (V+W) f = fun z => R.smear i N V f z + R.smear i N W f z :=
    funext (smear_add R i N V W f)
  rw [Renormalization.field,h,read_add _ _ (smear_expansion _ _ _ _ _) (smear_expansion _ _ _ _ _),
    map_add,Renormalization.field,Renormalization.field]
  abel_nf
  simp only [add_assoc]

theorem field_smul (c : ℂ) :
    R.field i N (c • V) f U = c • R.field i N V f U := by
  have h : R.smear i N (c • V) f = fun z => c • R.smear i N V f z :=
    funext fun z => smear_smul R i N V f z c
  rw [Renormalization.field,h,read_scale,Renormalization.field,smul_sub,smul_eq_mul,
    map_mul,Algebra.smul_def c (algebraMap _ _ _)]

#print axioms XuGap.CommonOS.field_sub
#print axioms XuGap.CommonOS.field_add
#print axioms XuGap.CommonOS.field_smul

end XuGap.CommonOS
