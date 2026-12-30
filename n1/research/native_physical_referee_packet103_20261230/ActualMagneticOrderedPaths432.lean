import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace ActualMagneticOrderedPaths432

variable {R : Type*} [NormedRing R]
/-- The actual ordered path product: two records use exactly the same
edge occurrences, including inverse or repeated links. Unit bounds
represent literal adjoint transports in the same seam frames. -/
def prodA (path : List (R×R)) : R := (path.map Prod.fst).prod
def prodB (path : List (R×R)) : R := (path.map Prod.snd).prod

theorem prodA_norm_le_one [NormOneClass R] (p : List (R×R))
    (hA : ∀ a∈p, ‖a.1‖≤1) : ‖prodA p‖≤1 := by
  induction p with
  | nil => simp [prodA]
  | cons a p ih =>
    have ha := hA a (by simp)
    have hp := ih (fun x hx=>hA x (by simp [hx]))
    unfold prodA
    simp only [List.map_cons,List.prod_cons]
    calc
      _≤‖a.1‖*‖prodA p‖:=norm_mul_le _ _
      _≤1*1:=mul_le_mul ha hp (norm_nonneg _) (by norm_num)
      _=1:=by norm_num

theorem prodB_norm_le_one [NormOneClass R] (p : List (R×R))
    (hB : ∀ a∈p, ‖a.2‖≤1) : ‖prodB p‖≤1 := by
  induction p with
  | nil => simp [prodB]
  | cons a p ih =>
    have ha := hB a (by simp)
    have hp := ih (fun x hx=>hB x (by simp [hx]))
    unfold prodB
    simp only [List.map_cons,List.prod_cons]
    calc
      _≤‖a.2‖*‖prodB p‖:=norm_mul_le _ _
      _≤1*1:=mul_le_mul ha hp (norm_nonneg _) (by norm_num)
      _=1:=by norm_num

/-- Exact ordered link product price growing only with physical
path length. No independence, representative switch or collapsed
endpoint is used. -/
theorem actual_ordered_path_perturb [NormOneClass R] (p : List (R×R))
    (δ : ℝ) (hδ : 0≤δ)
    (hA : ∀ a∈p, ‖a.1‖≤1)
    (hB : ∀ a∈p, ‖a.2‖≤1)
    (hD : ∀ a∈p, ‖a.1-a.2‖≤δ) :
    ‖prodA p-prodB p‖≤(p.length:ℝ)*δ := by
  induction p with
  | nil => simp [prodA,prodB]
  | cons a p ih =>
    have hpA : ∀ x∈p,‖x.1‖≤1 := fun x hx=>hA x (by simp [hx])
    have hpB : ∀ x∈p,‖x.2‖≤1 := fun x hx=>hB x (by simp [hx])
    have hpD : ∀ x∈p,‖x.1-x.2‖≤δ := fun x hx=>hD x (by simp [hx])
    have hind := ih hpA hpB hpD
    have hp := prodA_norm_le_one p hpA
    have hb := hB a (by simp)
    have hd := hD a (by simp)
    have he : prodA (a::p)-prodB (a::p) =
        (a.1-a.2)*prodA p+a.2*(prodA p-prodB p) := by
      simp only [prodA,prodB,List.map_cons,List.prod_cons]
      noncomm_ring
    rw [he]
    calc
      _≤‖(a.1-a.2)*prodA p‖+‖a.2*(prodA p-prodB p)‖:=norm_add_le _ _
      _≤‖a.1-a.2‖*‖prodA p‖+‖a.2‖*‖prodA p-prodB p‖:=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _≤δ*1+1*((p.length:ℝ)*δ):=add_le_add
        (mul_le_mul hd hp (norm_nonneg _) hδ)
        (mul_le_mul hb hind (norm_nonneg _) (by norm_num))
      _=((a::p).length:ℝ)*δ:=by simp; ring

/-- Original complete weighted path coefficient price, per actual
root row. Every path occurrence has its own original coefficient
and its own literal length. This is the row part of Schur input,
before true matrix evaluation and no independent source norm. -/
theorem actual_complete_root_weighted_price [NormOneClass R]
    {I : Type*} [Fintype I] (path : I→List (R×R))
    (coef : I→ℝ) (δ C : ℝ) (hδ : 0≤δ)
    (hA : ∀ i a, a∈path i → ‖a.1‖≤1)
    (hB : ∀ i a, a∈path i → ‖a.2‖≤1)
    (hD : ∀ i a, a∈path i → ‖a.1-a.2‖≤δ)
    (hMoment : (∑ i,|coef i| *((path i).length:ℝ))≤C) :
    (∑ i,|coef i| * ‖prodA (path i)-prodB (path i)‖)≤C*δ := by
  calc
    _≤∑ i,|coef i| * (((path i).length:ℝ)*δ) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (actual_ordered_path_perturb (path i) δ hδ (hA i) (hB i) (hD i)) (abs_nonneg _)
    _=(∑ i,|coef i| *((path i).length:ℝ))*δ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _≤_:=mul_le_mul_of_nonneg_right hMoment hδ

end ActualMagneticOrderedPaths432
#print axioms ActualMagneticOrderedPaths432.prodA_norm_le_one
#print axioms ActualMagneticOrderedPaths432.prodB_norm_le_one
#print axioms ActualMagneticOrderedPaths432.actual_ordered_path_perturb
#print axioms ActualMagneticOrderedPaths432.actual_complete_root_weighted_price

