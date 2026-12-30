import LatticeDag.XiSymmetry
import SectorGap.PointGram
import SectorGap.AxisSpin

/-!
# Point kernels on an ordered line

The central element (−1,1) reverses the line and negates a vector.
Translation and even exchange then swap the two insertions.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Matrix Point LatticeDag.Xi LatticeDag.Charges

variable {L : Type} [AddCommGroup L] [Module ℂ L]

def entry (K : Ker L) (d : ℝ) (V W : L) := K 2 (axis 0 d) ![V,W]

theorem smul_left (K : Ker L) (d : ℝ) (V W : L) (a : ℂ) :
    entry K d (a • V) W = a * entry K d V W := by
  have f (X : L) : Function.update ![V,W] 0 X = ![X,W] := by
    funext i
    fin_cases i <;> rfl
  simpa only [f, entry, smul_eq_mul] using
    (K 2 (axis 0 d)).map_update_smul ![V,W] 0 a V

theorem smul_right (K : Ker L) (d : ℝ) (V W : L) (a : ℂ) :
    entry K d V (a • W) = a * entry K d V W := by
  have f (X : L) : Function.update ![V,W] 1 X = ![V,X] := by
    funext i
    fin_cases i <;> rfl
  simpa only [f, entry, smul_eq_mul] using
    (K 2 (axis 0 d)).map_update_smul ![V,W] 1 a W

theorem neg_left (K : Ker L) (d : ℝ) (V W : L) :
    entry K d (-V) W = -entry K d V W := by
  simpa only [neg_one_smul, neg_one_mul] using smul_left K d V W (-1)

theorem neg_right (K : Ker L) (d : ℝ) (V W : L) :
    entry K d V (-W) = -entry K d V W := by
  simpa only [neg_one_smul, neg_one_mul] using smul_right K d V W (-1)

theorem apart {x y : ℝ} (h : x < y) : Function.Injective (axis x y) := by
  have s : StrictMono fun i => axis x y i 0 := fun {_ _} hij => axis_order h _ _ hij
  exact fun _ _ e => s.injective (congrArg (fun z : E4 => z 0) e)

theorem euc_time (d : ℝ) : euc (timePoint d) = (d : ℂ) • (1 : M2) := by
  simp [timePoint, euc, EuclideanSpace.single_apply, Fin.sum_univ_four, tm]

variable {T : Theory} {K : Ker T.L} {d : ℝ}

theorem rotate (cl : Clauses T K) (hd : 0 < d) {A B : SL2}
    (g : Still A B) (V W : T.L) :
    entry K d (T.rot (A,B) V) (T.rot (A,B) W) = entry K d V W := by
  have k (u : ℝ) :
      euc (timePoint u) = A.1 * euc (timePoint u) * B.1ᵀ := by
    rw [euc_time,mul_smul_comm,mul_one,smul_mul_assoc,g.fixed]
  have r (j : Fin 2) : euc (axis 0 d j) = A.1 * euc (axis 0 d j) * B.1ᵀ := by
    fin_cases j <;> apply k
  have e : (fun j => T.rot (A,B) (![V,W] j)) = ![T.rot (A,B) V,T.rot (A,B) W] := by
    funext j
    fin_cases j <;> rfl
  simpa only [entry,e] using cl.rot 2 A B g.left g.right _ _ (apart hd) r ![V,W]

theorem exchange (cl : Clauses T K) (hd : 0 < d)
    {V : T.L} (ev : T.par V = V) (W : T.L) :
    entry K d (T.rot (-1,1) W) (T.rot (-1,1) V) = entry K d V W := by
  have ex := cl.even 2 0 1 rfl ![V,W] _ (apart hd) ev
  let y := axis 0 d ∘ Equiv.swap 0 1
  have hy : Function.Injective y := (apart hd).comp (Equiv.swap _ _).injective
  let z := fun j => -y j
  have hz : Function.Injective z := fun _ _ e => hy (neg_injective e)
  let R := T.rot (-1,1)
  have one : (1 : SL2).1 ∈ unitary M2 := one_mem _
  have h := cl.rot 2 (-1) 1 neg_one_unitary one y z hy (fun _ => euc_neg _) (![V,W] ∘ Equiv.swap 0 1)
  have w : (fun j => R ((![V,W] ∘ Equiv.swap 0 1) j)) = ![R W,R V] := by
    funext j
    fin_cases j <;> simp
  have x : (fun j => z j + timePoint d) = axis 0 d := by
    funext j
    have z0 : timePoint 0 = 0 := by ext i; simp [timePoint,EuclideanSpace.single_apply]
    fin_cases j <;> simp [z,y,axis,z0]
  have q := cl.trans 2 (timePoint d) z ![R W,R V] hz
  rw [x] at q
  exact q.trans (by rw [← w]; exact h.trans ex)

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.smul_left
#print axioms SectorGap.AxisTest.smul_right
#print axioms SectorGap.AxisTest.neg_left
#print axioms SectorGap.AxisTest.neg_right
#print axioms SectorGap.AxisTest.apart
#print axioms SectorGap.AxisTest.euc_time
#print axioms SectorGap.AxisTest.rotate
#print axioms SectorGap.AxisTest.exchange
