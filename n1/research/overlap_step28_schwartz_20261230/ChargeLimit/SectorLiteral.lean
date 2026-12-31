import ChargeLimit.SectorDegree
import ChargeLimit.SectorDensity

/-! The literal target word, including the six in each bilinear,
has degree at most two per insertion at arbitrary sites. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
namespace Degree
variable {n m : ℕ} {A B : Grassmann N}

lemma weaken (ha : Degree n A) (m : ℕ) : Degree (n+m) A := by
  induction m with
  | zero => exact ha
  | succ _ ih => exact ih.raise

lemma mul (ha : Degree n A) (hb : Degree m B) : Degree (n+m) (A*B) := by
  induction hb with
  | one m => rw [mul_one]; exact ha.weaken m
  | add _ _ i j => rw [mul_add]; exact i.add j
  | smul z _ i => rw [mul_smul_comm]; exact i.smul z
  | append p _ i => rw [← mul_assoc]; exact i.append p

lemma linear (p : Component N) : Degree 1 (gluino p) := by
  simpa only [one_mul] using (one 0).append p

lemma basic (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    Degree 2 (latticeField x U l) := by
  cases l with
  | bilinear u =>
    rw [latticeField]
    apply sub
    · exact sum _ fun _ => sum _ fun _ => sum _ fun _ =>
        ((linear _).mul (linear _)).smul _
    simpa only [Nat.cast_smul_eq_nsmul] using (one (N:=N) 2).smul ((6:ℕ):ℂ)
  | strength i j α =>
    rw [latticeField]
    exact sum _ fun _ => (linear _).raise.smul _

theorem literal (Z : MatrixZ) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) : Degree (2*k) (letters Z l x U) := by
  induction k with
  | zero => simpa [letters] using one (N:=N) 0
  | succ k ih =>
    rw [letters,List.ofFn_succ,List.prod_cons,Nat.mul_succ,add_comm (2*k)]
    exact (sum _ fun _ => (basic _ _ _).smul _).mul
      (ih (fun i => l i.succ) (fun i => x i.succ))

end Degree
end ChargeLimit.Sector
