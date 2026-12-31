import TotalJets.Profiles
import TotalJets.Derivatives
import LatticeDag.Ordered.Mean
import DerivativeFields.Leaves

/-! # Exact derivatives of ordinary and ordered products -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! A coefficient intertwining law suffices at every cutoff with both mean prescriptions. -/

open LatticeDag.Ordered
variable {k : ℕ} {P₀ : Programme}


def Compatible (R : Renormalization tr) : Prop :=
  ∀ μ V, fam R (D μ V) = S μ (fam R V)

theorem push_smear (tr : Trajectory) (μ : Fin 4) (i N : ℕ) (F : Fam) (f : Test) :
    OneMap.smear tr i N (push μ F) f = OneMap.smear tr i N F (dt μ f) := by
  funext U
  have e : push μ F i N = (F i N).embDomain (put μ) := rfl
  simp only [OneMap.smear, e, Finsupp.sum_embDomain, profile_put]

theorem Compatible.replace (h : Compatible R) (μ : Fin 4) (i N : ℕ) (V : Label) (f : Test) :
    R.smear i N (D μ V) f = R.smear i N ((-1 : ℂ) • V) (dt μ f) := by
  change OneMap.smear tr i N (fam R (D μ V)) f =
    OneMap.smear tr i N (fam R ((-1 : ℂ) • V)) (dt μ f)
  rw [h, map_smul]
  change OneMap.smear tr i N ((-1:ℂ) • push μ (fam R V)) f = _
  rw [OneMap.smear_smul, push_smear, OneMap.smear_smul]

theorem Compatible.smear (h : Compatible R) (μ : Fin 4) (i N : ℕ) (V : Label) (f : Test) :
    R.smear i N (D μ V) f = -R.smear i N V (dt μ f) := by
  rw [h.replace]
  change OneMap.smear tr i N (fam R ((-1:ℂ) • V)) (dt μ f) =
    -OneMap.smear tr i N (fam R V) (dt μ f)
  rw [map_smul, OneMap.smear_smul, neg_one_smul]

theorem Compatible.ordinary (h : Compatible R) (μ : Fin 4) (i N : ℕ) (V : Label) (f : Test) :
    R.field i N (D μ V) f = -R.field i N V (dt μ f) := by
  have e : R.field i N (D μ V) f = R.field i N ((-1:ℂ) • V) (dt μ f) := by
    funext U
    simp only [Renormalization.field, h.replace]
  rw [e]
  change OneMap.field tr i N (fam R ((-1:ℂ) • V)) (dt μ f) =
    -OneMap.field tr i N (fam R V) (dt μ f)
  rw [map_smul, OneMap.field_smul, neg_one_smul]

theorem Compatible.ordered (h : Compatible R) (μ : Fin 4) (i N : ℕ) (V : Label) (f : Test) :
    fieldAO R i N (D μ V) f = -fieldAO R i N V (dt μ f) := by
  have e : fieldAO R i N (D μ V) f = fieldAO R i N ((-1:ℂ) • V) (dt μ f) := by
    funext U
    simp only [fieldAO, meanO, h.replace]
  rw [e, fieldAO_smul, neg_one_smul]

/-! All slots of all ordered products and the original derivative leaf. -/

open LatticeDag.Ordered LatticeDag.Construct
variable {k : ℕ} {P₀ : Programme}


theorem Compatible.ordered_words (h : Compatible R)
    (μ : Fin 4) (i N : ℕ) (A : Fin k → Label) (f : Fin k → Test) (j : Fin k) (V : Label) :
    corrAO R i N (List.ofFn fun l => (update A j (D μ V) l, f l)) =
      -corrAO R i N (List.ofFn fun l => (update A j V l, testD μ j f l)) := by
  rw [← neg_one_mul, ← corrAO_smul, corrAO_ev, corrAO_ev]
  congr 1
  funext l
  by_cases a : l = j
  · subst l
    simp only [testD, update_self, h.ordered, fieldAO_smul]
    rw [neg_one_smul]
  simp only [testD, update_of_ne a]

theorem Compatible.ordinary_words (h : Compatible R)
    (μ : Fin 4) (i N : ℕ) (A : Fin k → Fam) (f : Fin k → Test) (j : Fin k) (V : Label) :
    OneMap.corr tr i N (update A j (fam R (D μ V))) f =
      -OneMap.corr tr i N (update A j (fam R V)) (testD μ j f) := by
  rw [← neg_one_mul, ← OneMap.corr_smul, OneMap.corr_eq, OneMap.corr_eq]
  congr 1
  funext l
  by_cases a : l = j
  · subst l
    simp only [testD, update_self, OneMap.field_smul, neg_one_smul]
    exact h.ordinary μ i N V (f j)
  simp only [testD, update_of_ne a]

theorem Compatible.rule (O : Selection P₀.R → Moves) {Y : Ordered.Fields P₀}
    (h : Compatible Y.R) :
    Rule P₀ (install O (fun _ => D) (fun _ => D_level)) Y.R := by
  intro s μ V p ε he
  refine Filter.Eventually.of_forall fun i => Filter.Eventually.of_forall fun N => ?_
  change ‖read Y.R s p (D μ V) i N - want Y.R s μ V p i N‖ < ε
  have e : read Y.R s p (D μ V) i N = want Y.R s μ V p i N :=
    h.ordered_words μ _ _ p.V p.f p.j V
  rwa [e, sub_self, norm_zero]

theorem Compatible.goal (O : Selection P₀.R → Moves) {Y : Ordered.Fields P₀}
    (h : Compatible Y.R) :
    Goal P₀ (install O (fun _ => D) (fun _ => D_level)) Y :=
  goal_of_rule (Compatible.rule O h)

#print axioms TotalJets.Compatible
#print axioms TotalJets.push_smear
#print axioms TotalJets.Compatible.replace
#print axioms TotalJets.Compatible.smear
#print axioms TotalJets.Compatible.ordinary
#print axioms TotalJets.Compatible.ordered
#print axioms TotalJets.Compatible.ordered_words
#print axioms TotalJets.Compatible.ordinary_words
#print axioms TotalJets.Compatible.rule
#print axioms TotalJets.Compatible.goal

end TotalJets
end
