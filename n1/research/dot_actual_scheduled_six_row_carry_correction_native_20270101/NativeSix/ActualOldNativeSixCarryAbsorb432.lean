import ActualOldNativeSixCarryBasePrice432
import ActualOldPhysicalDefectEnergyYoung432

/-! A local weighted absorption receiver for the true original six-row
corrections.  The weights may differ by anchor; no global weak condition
is assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
open Matrix
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]

theorem actualOldNativeSixCarryWeightedBase432 (D:Rows F B C K)
    (hbase:∀q:C,(∑i:Fin 2,∑a:Fin 3,(carry D (q,i,a))^2)≤2*coarseBase D q)
    (w:C→ℝ)(hw:∀q,0≤w q):
    (∑i:CC C,(carry D i)^2*w i.1)≤2*(∑q:C,w q*coarseBase D q) := by
  calc
    _ = ∑q:C,w q*(∑i:Fin 2,∑a:Fin 3,(carry D (q,i,a))^2) := by
      simp only [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q hq
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro a ha
      ring
    _ ≤ ∑q:C,w q*(2*coarseBase D q) :=
      Finset.sum_le_sum fun q _=>mul_le_mul_of_nonneg_left (hbase q) (hw q)
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem actualOldNativeSixCarryCorrectionAbsorb432 (D:Rows F B C K)
    (hbase:∀q:C,(∑i:Fin 2,∑a:Fin 3,(carry D (q,i,a))^2)≤2*coarseBase D q)
    (g η:C→ℝ)(r:CC C→ℝ)(hg0:∀q,0≤g q)(hη:∀q,0<η q)
    (hg:∀q:CC C,(∑j:CC C,|defectMatrix D q j|)≤g q.1)
    (hr:∀q:CC C,|(D.Mᵀ*ᵥeAll D-D.coarse) q|≤r q):
    |(∑q:C,mismatchEnergy D q)+(∑q:C,defectEnergy D q)|
      ≤ (∑q:C,(g q+η q)*coarseBase D q)
        +(∑i:CC C,r i^2/η i.1)/2 := by
  have hcorr:=actualOldNativeSixCorrectionPrice432 D (fun i=>g i.1) r hg hr
  have hgbase:=actualOldNativeSixCarryWeightedBase432 D hbase g hg0
  have hηbase:=actualOldNativeSixCarryWeightedBase432 D hbase η (fun q=>(hη q).le)
  have hYoung : 2*(∑i:CC C,|carry D i| *r i) ≤
      (∑i:CC C,(η i.1*(carry D i)^2+r i^2/η i.1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>by
      simpa [mul_assoc] using actualOldPhysicalYoungPrice432 (carry D i) (r i) (η i.1) (hη i.1)
  rw [Finset.sum_add_distrib] at hYoung
  have hηγ : (∑i:CC C,η i.1*(carry D i)^2)=∑i:CC C,(carry D i)^2*η i.1 := by
    exact Finset.sum_congr rfl fun i _=>by ring
  rw [hηγ] at hYoung
  have hsum : (∑q:C,(g q+η q)*coarseBase D q)=
    (∑q:C,g q*coarseBase D q)+(∑q:C,η q*coarseBase D q):=by
      simp_rw [add_mul,Finset.sum_add_distrib]
  rw [hsum]
  linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSixCarryCorrectionAbsorb432
