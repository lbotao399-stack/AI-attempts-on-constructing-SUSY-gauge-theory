import ChargeLimit.SectorGenerator

/-! Exact finite interpolation on the sum of the row actions.
The operator need not be semisimple on the whole space. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap
variable {L : Regulators} {g : 𝓢(Points k,ℂ)}
variable {C : MatrixZ}

def transfer (Z : MatrixZ) (v : Rows k) (l : Fin k → Paper.Field) :=
  ∑ m, entry Z l m * v m

def roots (j : Range k) : List (Range k) := (Finset.univ.erase j).toList

def lagrange (j : Range k) (s : List (Range k)) (z : ℂ) : ℂ :=
  (s.map fun q => (z - (q.val:ℂ)) / ((j.val:ℂ) - q.val)).prod

lemma diag_ne {j q : Range k} (h : j ≠ q) : (j.val:ℂ) - q.val ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast fun e => h (Subtype.ext e))

theorem lagrange_pick (j q : Range k) : lagrange j (roots j) q.val = pick j.val q.val := by
  by_cases h : q = j
  · subst q
    rw [lagrange,List.prod_eq_one]
    · simp [pick]
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    have hn := (Finset.mem_erase.mp (Finset.mem_toList.mp hq)).1
    exact div_self (diag_ne hn.symm)
  have hn := (sub_ne_zero.mp (diag_ne h))
  rw [pick,if_neg hn,lagrange]
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨q,Finset.mem_toList.mpr
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ q⟩),by rw [sub_self,zero_div]⟩

def evaluate (C : MatrixZ) (j : Range k) (v : Rows k) : List (Range k) → Rows k
  | [] => v
  | q :: s => fun l =>
    (generator C (evaluate C j v s) l - (q.val:ℂ) * evaluate C j v s l) /
      ((j.val:ℂ) - q.val)

lemma generator_transfer (h : Implements C Z) (v : Rows k) (l : Fin k → Paper.Field) :
    generator C (transfer Z v) l = ∑ m, (total m:ℂ) * entry Z l m * v m :=
  generator_expand h v l

theorem evaluate_expand (h : Implements C Z) (j : Range k) (v : Rows k)
    (s : List (Range k)) :
    evaluate C j (transfer Z v) s =
      transfer Z (fun m => lagrange j s (total m) * v m) := by
  induction s with
  | nil =>
    simp only [lagrange,List.map_nil,List.prod_nil,one_mul,evaluate]
  | cons q s ih =>
    funext l
    rw [evaluate,ih]
    dsimp only
    rw [generator_transfer h,transfer,transfer,Finset.mul_sum,
      ← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [lagrange,lagrange,List.map_cons,List.prod_cons]
    ring

end ChargeLimit.Sector
