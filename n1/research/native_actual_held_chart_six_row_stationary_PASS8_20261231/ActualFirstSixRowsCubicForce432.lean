import OriginalActualSixPhysicalRows851

/-! Genuine degree-three active part of the literal first six rows.
The mismatch is retained before reanchoring the actual active
force. Coefficient algebra only; the physical jets are the actual
same-copy dF/dQ/D² and copied carry sources, not guessed rows. -/
noncomputable section
namespace XuGap.ActualSixPhysicalRows851
open Matrix
open scoped BigOperators Matrix
variable {F B:Type} {A:Type*}[Fintype F][Fintype B]

def actualFirstSixRowsCubic432
    (e1 e2 d2 v1 v2:InputRow F B→ℝ):ℝ:=
  ∑p, ((e1 p-v1 p)*d2 p + v1 p*(e2 p+d2 p)+v2 p*e1 p)

/-- Fine/noise squared residual and the ACTIVE mismatch recombine;
coarse/complement/defect are B-only at this active derivative. -/
theorem actualFirstSixRowsCubic_exact432
    (e1 e2 d2 v1 v2:InputRow F B→ℝ):
    actualFirstSixRowsCubic432 e1 e2 d2 v1 v2=
      ∑p,(e1 p*d2 p+v1 p*e2 p+v2 p*e1 p):=by
  unfold actualFirstSixRowsCubic432
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Force at one actual active column: L0=D_a e1,
L1=D_a e2, D2=D_a(e_raw−e_aff)_2. Actual carry held fixed. -/
def actualFirstSixRowsForce432
    (e1 d2 v1 v2:InputRow F B→ℝ)
    (L0 L1 D2:InputRow F B→A→ℝ)(u:A):ℝ:=
  ∑p,(L0 p u*d2 p+D2 p u*e1 p+L1 p u*v1 p+L0 p u*v2 p)

/-- Exact coefficient expansion along one actual active direction
with its measured first jets. This isolates the linear coefficient;
higher true physical Taylor terms cannot change it. -/
theorem actualFirstSixRowsForce_coeff432
    (e1 e2 d2 v1 v2:InputRow F B→ℝ)
    (L0 L1 D2:InputRow F B→A→ℝ)(u:A)(s:ℝ):
    actualFirstSixRowsCubic432 (fun p=>e1 p+s*L0 p u)
      (fun p=>e2 p+s*L1 p u) (fun p=>d2 p+s*D2 p u) v1 v2 =
    actualFirstSixRowsCubic432 e1 e2 d2 v1 v2+
      s*actualFirstSixRowsForce432 e1 d2 v1 v2 L0 L1 D2 u+
      s^2*(∑p,L0 p u*D2 p u):=by
  rw [actualFirstSixRowsCubic_exact432,actualFirstSixRowsCubic_exact432]
  unfold actualFirstSixRowsForce432
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Exact measured cut/ideal telescope, retaining the actual row p
once in each of the four force contributions. No absolute of a
signed sum is used to assert a rooted price. -/
theorem actualFirstSixRowsForce_difference432
    (e1c e1i d2c d2i v1c v1i v2c v2i:InputRow F B→ℝ)
    (L0c L0i L1c L1i D2c D2i:InputRow F B→A→ℝ)(u:A):
    actualFirstSixRowsForce432 e1c d2c v1c v2c L0c L1c D2c u-
      actualFirstSixRowsForce432 e1i d2i v1i v2i L0i L1i D2i u=
    ∑p,((L0c p u-L0i p u)*d2i p+L0c p u*(d2c p-d2i p)+
        (D2c p u-D2i p u)*e1i p+D2c p u*(e1c p-e1i p)+
        (L1c p u-L1i p u)*v1i p+L1c p u*(v1c p-v1i p)+
        (L0c p u-L0i p u)*v2i p+L0c p u*(v2c p-v2i p)):=by
  unfold actualFirstSixRowsForce432
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

end XuGap.ActualSixPhysicalRows851
#print axioms XuGap.ActualSixPhysicalRows851.actualFirstSixRowsCubic_exact432
#print axioms XuGap.ActualSixPhysicalRows851.actualFirstSixRowsForce_coeff432
#print axioms XuGap.ActualSixPhysicalRows851.actualFirstSixRowsForce_difference432
