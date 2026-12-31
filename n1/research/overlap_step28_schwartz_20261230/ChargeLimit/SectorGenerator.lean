import ChargeLimit.SectorLimits

/-! The input-column charge acts on the actual mixed rows when
C Z = Z diag(charge). This needs no inverse of the mixing matrix. -/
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

abbrev Rows (k : ℕ) := (Fin k → Paper.Field) → ℂ

def Implements (C Z : MatrixZ) : Prop :=
  ∀ i j, (C * Z) i j = (charge j:ℂ) * Z i j

def generator (C : MatrixZ) (v : Rows k) (l : Fin k → Paper.Field) :=
  ∑ i, ∑ j, C (l i) j * v (Function.update l i j)

lemma entry_at (Z : MatrixZ) (l m : Fin k → Paper.Field) (i : Fin k) (j : Paper.Field) :
    entry Z (Function.update l i j) m =
      Z j (m i) * ∏ r ∈ Finset.univ.erase i, Z (l r) (m r) := by
  rw [entry,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]

lemma entry_action (h : Implements C Z) (l m : Fin k → Paper.Field) (i : Fin k) :
    (∑ j, C (l i) j * entry Z (Function.update l i j) m) =
      (charge (m i):ℂ) * entry Z l m := by
  simp only [entry_at,← mul_assoc]
  rw [← Finset.sum_mul,← Matrix.mul_apply,h,entry,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),mul_assoc]

theorem eigenvector (h : Implements C Z) (m : Fin k → Paper.Field) :
    generator C (fun l => entry Z l m) = fun l => (total m:ℂ) * entry Z l m := by
  funext l
  simp only [generator,entry_action h,total,Int.cast_sum,Finset.sum_mul]

theorem generator_expand (h : Implements C Z) (v : Rows k) (l : Fin k → Paper.Field) :
    generator C (fun p => ∑ m, entry Z p m * v m) l =
      ∑ m, (total m:ℂ) * entry Z l m * v m := by
  simp only [generator,Finset.mul_sum,← mul_assoc]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [← Finset.sum_mul]
  change generator C (fun p => entry Z p m) l * _ = _
  rw [eigenvector h]

end ChargeLimit.Sector
