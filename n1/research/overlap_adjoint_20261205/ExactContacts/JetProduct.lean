import ExactContacts.JetLaw
import TotalJets.Products

/-!
# The actual derivative clause for all smooth realizations

The period and cutoff do not have to be large. The sign rule
holds in every slot, with the ordered or ordinary mean, before
passing to a selection or using a pointwise realization.
-/

noncomputable section
open Filter Function GoT LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Construct
open TotalJets DerivativeFields
namespace ExactContacts.Jet

variable {tr : Trajectory} (R : Renormalization tr)

theorem packed_smear (i N : ℕ) (V : Label) (f : Test) :
    (packed R).smear i N V f = R.smear i N V f := by
  funext U
  refine Finset.sum_congr rfl fun x _ => congrArg ((tr.a N ^ 4 : ℂ) • ·) ?_
  exact Finsupp.sum_mapDomain_index (f:=sort) (s:=R.ren i N V)
    (h:=fun γ P => profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P)
    (fun _ => by simp) (fun _ _ _ => by simp [smul_add]) |>.trans
    (Finset.sum_congr rfl fun γ _ => by simp only [profile_perm (perm γ)])

theorem packed_word (i N : ℕ) (w : BoundsSplit.Word) :
    corrAO (packed R) i N w = corrAO R i N w := by
  simp only [corrAO,fieldAO,meanO,packed_smear]

variable {R}

theorem Regular.smear (r : Regular R) (μ : Fin 4) (i N : ℕ) (V : Label) (f : Test) :
    R.smear i N (D μ V) f = -R.smear i N V (dt μ f) := by
  simpa only [packed_smear] using Compatible.smear r μ i N V f

theorem Regular.field (r : Regular R) (μ : Fin 4) (i N : ℕ) (V : Label) (f : Test) :
    R.field i N (D μ V) f = -R.field i N V (dt μ f) := by
  funext U
  simpa only [Pi.neg_apply,Renormalization.field,packed_smear] using
    congrFun (Compatible.ordinary r μ i N V f) U

theorem Regular.ordered (r : Regular R) (μ : Fin 4) (i N : ℕ) (V : Label) (f : Test) :
    fieldAO R i N (D μ V) f = -fieldAO R i N V (dt μ f) := by
  funext U
  simpa only [Pi.neg_apply,fieldAO,meanO,packed_smear] using
    congrFun (Compatible.ordered r μ i N V f) U

theorem Regular.words (r : Regular R) {k : ℕ}
    (μ : Fin 4) (i N : ℕ) (A : Fin k → Label) (f : Fin k → Test) (j : Fin k) (V : Label) :
    corrAO R i N (List.ofFn fun l => (update A j (D μ V) l,f l)) =
      -corrAO R i N (List.ofFn fun l => (update A j V l,testD μ j f l)) := by
  simpa only [packed_word] using Compatible.ordered_words r μ i N A f j V

variable {P : Programme} (o : Selection P.R → Moves) {Y : Ordered.Fields P}

def physical (P : Programme) (o : Selection P.R → Moves) :=
  install o (fun _ => D) (fun _ => D_level)

theorem Regular.goal (h : Regular Y.R) : Goal P (physical P o) Y := by
  apply goal_of_rule
  intro s μ V t ε he
  refine Eventually.of_forall fun i => Eventually.of_forall fun N => ?_
  have e : read Y.R s t (D μ V) i N = want Y.R s μ V t i N :=
    h.words μ _ _ t.V t.f t.j V
  change ‖read Y.R s t (D μ V) i N - want Y.R s μ V t i N‖ < ε
  rwa [e,sub_self,norm_zero]

end ExactContacts.Jet
