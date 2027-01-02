import ExactContacts.JetLarge
import ExactContacts.Inserted

/-!
# Eliminating the test derivatives in one relation

The same label works in every slot and for both tori. Each
partial integration reverses the sign. No derivative is divided
out and every summand of the original relation is retained.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi TotalJets
namespace ExactContacts.Jet

def single (V : Label) (γ : List (Fin 4)) : Label :=
  γ.foldl (fun W μ => -D μ W) V

def combine (d : List (Label × List (Fin 4))) : Label :=
  (d.map fun p => single p.1 p.2).sum

variable (F : Test → Label →ₗ[ℂ] ℂ)
  (a : ∀ μ V f, F f (D μ V) = -F (partialT μ f) V)
include a

theorem single_read (V : Label) (γ : List (Fin 4)) (f : Test) :
    F f (single V γ) = F (Recon.dirs γ f) V := by
  induction γ generalizing V with
  | nil => rfl
  | cons μ γ h =>
    change F f (single (-(D μ V)) γ) = F (partialT μ (Recon.dirs γ f)) V
    rw [h,map_neg,a,neg_neg]

theorem combine_read (d : List (Label × List (Fin 4))) (f : Test) :
    F f (combine d) = (d.map fun p => F (Recon.dirs p.2 f) p.1).sum := by
  simp only [combine,map_list_sum,List.map_map,Function.comp_def,single_read F a]

omit a
variable {P : Programme} (X : Auxiliary P) (i N : ℕ) (u v : Xi.Word Label)

def small (f : Test) : Label →ₗ[ℂ] ℂ where
  toFun V := X.corr i N (u ++ (V,f) :: v)
  map_add' V W := by simpa only [one_smul,one_mul] using Periodic.corr_label X i N u v V W 1 f
  map_smul' c V := by
    simpa only [add_zero,Split.corr_zero_label,smul_eq_mul,RingHom.id_apply] using
      Periodic.corr_label X i N u v V 0 c f

variable {X} (r : Regular X.R0) (d : List (Label × List (Fin 4))) (f : Test)
include r

theorem one_A :
    relationAt (corr0 X) d u v f i N = corr0 X i N (u ++ (combine d,f) :: v) :=
  (combine_read (large (Ordered.atZero X.R0) i N u v) (large_der i N u v r.at_zero) d f).symm

theorem one_P :
    relationAt X.corr d u v f i N = X.corr i N (u ++ (combine d,f) :: v) :=
  (combine_read (small X i N u v) (fun μ V f => corr_der i N r μ V f u v) d f).symm

end ExactContacts.Jet
