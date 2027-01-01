import ExactContacts.JetSeed
import LatticeDag.PeriodicAlgebra
import LatticeDag.Split.Fields.PLimits

/-!
# Exact derivatives of the magnetic fields

The A mean and the entire double cover are differentiated at
the same cutoff. No support, chart or positivity premise occurs
in the field identity.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.OneMap
open TotalJets
namespace ExactContacts.Jet

variable {P : Programme} (X : Auxiliary P) (i N : ℕ)

theorem collect_periodic (r : Rows) (f : Test) :
    Periodic.smear X N (collect r) f = Periodic.smear X N r f := by
  funext U
  refine Finset.sum_congr rfl fun y _ => congrArg ((P.tr.a N ^ 4 : ℂ) • ·) ?_
  exact Finsupp.sum_mapDomain_index (f:=sort) (s:=r)
    (h:=fun γ Q => profile γ f (X.pos N y) • Magnetic.polyAt (P.tr.a N) U y Q)
    (fun _ => by simp) (fun _ _ _ => by simp [smul_add]) |>.trans
    (Finset.sum_congr rfl fun γ _ => by simp only [profile_perm (perm γ)])

theorem insert_periodic (F : Fam) (μ : Fin 4) (f : Test) :
    Periodic.smear X N (S μ F i N) f = -Periodic.smear X N (F i N) (partialT μ f) := by
  change Periodic.smear X N ((-1 : ℂ) • (F i N).embDomain (put μ)) f = _
  funext U
  simp only [Periodic.smear,neg_one_smul,Pi.neg_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.sum_neg_index (fun _ => by simp),Finsupp.sum_embDomain,← smul_neg]
  simp only [Finsupp.sum,profile_put,map_neg,smul_neg,Finset.sum_neg_distrib]
  rfl

variable {X} (r : Regular X.R0)
include r

theorem periodic_der (μ : Fin 4) (V : Label) (f : Test) :
    Periodic.smear X N (X.R0.ren i N (D μ V)) f =
      -Periodic.smear X N (X.R0.ren i N V) (partialT μ f) := by
  rw [← collect_periodic X N,← collect_periodic X N (X.R0.ren i N V)]
  change Periodic.smear X N (fam (packed X.R0) (D μ V) i N) f =
    -Periodic.smear X N (fam (packed X.R0) V i N) (partialT μ f)
  rw [r μ V,insert_periodic]

theorem field_der (μ : Fin 4) (V : Label) (f : Test) :
    X.field i N (D μ V) f = -X.field i N V (partialT μ f) := by
  rw [Periodic.field_eq,Periodic.field_eq,periodic_der i N r,r.smear]
  have e : dt μ f = partialT μ f := rfl
  rw [e,← neg_one_smul ℂ (X.R0.smear _ _ _ _),Compact.expect_smul]
  funext U
  simp only [Pi.sub_apply,Pi.neg_apply,neg_one_mul,map_neg,neg_sub_neg,neg_sub]

theorem corr_der (μ : Fin 4) (V : Label) (f : Test) (u v : Xi.Word Label) :
    X.corr i N (u ++ (D μ V,f) :: v) =
      -X.corr i N (u ++ (V,partialT μ f) :: v) := by
  rw [Periodic.corr_split,Periodic.corr_split,field_der i N r,mul_neg,neg_mul,
    ← neg_one_smul ℂ (_ * _ * _),Periodic.expect_smul,neg_one_mul]

end ExactContacts.Jet
