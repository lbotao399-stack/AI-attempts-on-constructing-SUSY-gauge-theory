import ChargeLimit.SectorWindow

/-! Graded mixing keeps the sharper word degree, counting one
per strength and two per bilinear, including repeated sites. -/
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

def cost : Paper.Field → ℕ
  | .bilinear _ => 2
  | .strength _ _ _ => 1

def budget (l : Fin k → Paper.Field) := ∑ i, cost (l i)

lemma mixed_degree (h : Graded Z) (i : Paper.Field) (x : Lattice N)
    (U : GaugeField (N*2)) : Degree (cost i) (Finite.mixed Z x U i) := by
  rw [Finite.mixed]
  apply Degree.sum
  intro j
  by_cases he : i.fermionic ↔ j.fermionic
  · have hq : cost i = cost j := by
      cases i <;> cases j <;> simp_all [Paper.Field.fermionic,cost]
    rw [hq]
    apply Degree.smul
    cases j with
    | bilinear u => exact Degree.basic _ _ _
    | strength a b α =>
      rw [latticeField]
      exact Degree.sum _ fun _ => (Degree.linear _).smul _
  rw [h _ _ he,zero_smul]
  exact Degree.zero _

theorem graded_degree (h : Graded Z) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) : Degree (budget l) (letters Z l x U) := by
  induction k with
  | zero => simpa [letters,budget] using Degree.one (N:=N) 0
  | succ k ih =>
    rw [letters,List.ofFn_succ,List.prod_cons,budget,Fin.sum_univ_succ]
    exact (mixed_degree h _ _ _).mul (ih (fun i => l i.succ) (fun i => x i.succ))

theorem sharp_support (hw : IndexWindow N c) (hz : Graded Z)
    (h : weighted β c (letters Z l x) U ≠ 0) :
    ∃ j : ℤ, index U = (j:ℂ) ∧ (4:ℤ) ∣ j ∧ |j| ≤ (budget l:ℤ) := by
  obtain ⟨m,hm⟩ := multiple hw h
  change (wilsonWeight β c U:ℂ) * reading (opposite N) (fermionLinks U) _ ≠ 0 at h
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h
  obtain ⟨j,hj,he⟩ := (graded_degree hz l x U).index_bound _ _
    (hw β U (by exact_mod_cast hu)).1 hv
  have hd : (j:ℂ) = ((4*m:ℤ):ℂ) := hj.symm.trans hm
  exact ⟨j,hj,⟨m,by exact_mod_cast hd⟩,he⟩

end ChargeLimit.Sector
