import ResidualLaw.SeaPartition

/-! Enumerate oriented pairings by first deletion. The tail index
gives the exact sign. Repeated positions are never deduplicated. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

variable {ι : Type}

def sea_wicks : List ι → List (ℂ × List (ι × ι))
  | [] => [(1,[])]
  | i::l => (List.ofFn fun j : Fin l.length =>
      (sea_wicks (l.eraseIdx j.val)).map fun e =>
        ((-1:ℂ)^j.val * e.1,(i,l.get j)::e.2)).flatten
termination_by l => l.length
decreasing_by simp only [List.length_cons,List.length_eraseIdx]; split <;> omega

theorem sea_wicks_sum {E : Type} [AddCommMonoid E] (i : ι) (l : List ι)
    (G : ℂ × List (ι × ι) → E) :
    ((sea_wicks (i::l)).map G).sum =
      ∑ j : Fin l.length, ((sea_wicks (l.eraseIdx j.val)).map fun e =>
        G ((-1:ℂ)^j.val * e.1,(i,l.get j)::e.2)).sum := by
  rw [sea_wicks,List.map_flatten,List.sum_flatten,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,List.map_map,Function.comp_def]

theorem sea_wicks_degree (l : List ι) (e : ℂ × List (ι × ι)) (h : e ∈ sea_wicks l) :
    ‖e.1‖ = 1 ∧ 2 * e.2.length = l.length := by
  cases l with
  | nil =>
    simp only [sea_wicks,List.mem_singleton] at h
    subst e
    simp
  | cons i l =>
    rw [sea_wicks,List.mem_flatten] at h
    obtain ⟨t,ht,he⟩ := h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨hn,hk⟩ := sea_wicks_degree (l.eraseIdx j.val) p hp
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,hn,mul_one,true_and,List.length_cons]
    rw [List.length_eraseIdx,if_pos j.isLt] at hk
    have hj := j.isLt; omega
termination_by l.length
decreasing_by subst_vars; simp only [List.length_cons,List.length_eraseIdx]; split <;> omega

theorem sea_wicks_slots (l : List ι) (e : ℂ × List (ι × ι)) (h : e ∈ sea_wicks l) :
    (e.2.flatMap fun ij => [ij.1,ij.2]).Perm l := by
  cases l with
  | nil =>
    simp only [sea_wicks,List.mem_singleton] at h
    subst e
    exact List.Perm.nil
  | cons i l =>
    rw [sea_wicks,List.mem_flatten] at h
    obtain ⟨t,ht,he⟩ := h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have q := sea_wicks_slots (l.eraseIdx j.val) p hp
    exact List.Perm.cons i ((List.Perm.cons (l.get j) q).trans
      (List.getElem_cons_eraseIdx_perm j.isLt))
termination_by l.length
decreasing_by subst_vars; simp only [List.length_cons,List.length_eraseIdx]; split <;> omega

def sea_contract (A : ι × ι → ℂ) (l : List ι) : ℂ :=
  ((sea_wicks l).map fun e => e.1 * (e.2.map A).prod).sum

theorem sea_contract_cons (A : ι × ι → ℂ) (i : ι) (l : List ι) :
    sea_contract A (i::l) =
      ∑ j : Fin l.length, (-1:ℂ)^j.val * A (i,l.get j) * sea_contract A (l.eraseIdx j.val) := by
  rw [sea_contract,sea_wicks_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sea_contract,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp only [List.map_cons,List.prod_cons]
  ring

variable (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0)
    (mark : Bool) (x : ι → Test r.slots)

include h hm hm1 in
theorem sea_wick (l : List ι) :
    sea_source U m mark (letters (l.map x)) =
      vacuum U m * sea_contract
        (fun ij => (x ij.1 ᵥ* sea_kernel U m mark) ⬝ᵥ x ij.2) l := by
  cases l with
  | nil =>
    change sea_source U m mark 1 = _
    simp [sea_source_empty,sea_contract,sea_wicks]
  | cons i l =>
    rw [List.map_cons,sea_source_ordered r.beta U h hm hm1,sea_contract_cons,mul_sum]
    refine Fintype.sum_equiv (finCongr (show (l.map x).length = l.length from List.length_map x)) _ _ ?_
    intro j
    rw [List.eraseIdx_map,sea_wick (l.eraseIdx j.val)]
    simp only [List.get_eq_getElem,List.getElem_map,finCongr_apply,Fin.coe_cast]
    ring
termination_by l.length
decreasing_by subst_vars; simp only [List.length_cons,List.length_eraseIdx]; split <;> omega

#print axioms XuGap.sea_wicks
#print axioms XuGap.sea_wicks_sum
#print axioms XuGap.sea_wicks_degree
#print axioms XuGap.sea_wicks_slots
#print axioms XuGap.sea_contract
#print axioms XuGap.sea_contract_cons
#print axioms XuGap.sea_wick
end XuGap
