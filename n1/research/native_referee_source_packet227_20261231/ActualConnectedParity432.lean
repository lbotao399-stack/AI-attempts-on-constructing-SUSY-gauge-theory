import ActualSourceRestriction432

/-! Literal parity bookkeeping of original finite connected source
terms. The physical gauge coefficient is even; every fermion
contraction consumes TWO ordered open letters. Thus the label
parity is unchanged by integration, including after Local split.
This file proves the finite combinatorial/parity receivers, not
the complete conditional integration construction. -/
namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open scoped BigOperators
noncomputable section

def labelOdd (w : CalibrationWord) (j : ℕ) : Bool :=
  (w[j]?.map fun s => s.tag.odd).getD false
def labelCount (w : CalibrationWord) (B : Finset ℕ) : ℕ :=
  (B.filter (labelOdd w)).card

theorem labelCount_disjoint_union (w : CalibrationWord) {B C : Finset ℕ}
    (h : Disjoint B C) : labelCount w (B∪C)=labelCount w B+labelCount w C := by
  unfold labelCount
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

def obsDegree {n : ℕ} (p : ℕ) (X : Obs n) : Prop :=
  obsParity n X = ((-1:ℂ)^p) • X

theorem obsDegree_scalar {n : ℕ} (c : ℂ) : obsDegree 0 (algebraMap ℂ (Obs n) c) := by
  simp [obsDegree]

theorem obsDegree_mul {n : ℕ} {p q : ℕ} {X Y : Obs n}
    (hX : obsDegree p X) (hY : obsDegree q Y) : obsDegree (p+q) (X*Y) := by
  unfold obsDegree at *
  rw [map_mul,hX,hY,pow_add,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem obsDegree_smul {n : ℕ} {p : ℕ} {X : Obs n} (c : ℂ) (h : obsDegree p X) :
    obsDegree p (c • X) := by
  unfold obsDegree at *
  rw [map_smul,h,smul_comm]

theorem obsDegree_add {n : ℕ} {p : ℕ} {X Y : Obs n} (hX : obsDegree p X)
    (hY : obsDegree p Y) : obsDegree p (X+Y) := by
  unfold obsDegree at *
  rw [map_add,hX,hY,smul_add]

theorem obsDegree_pairs {n : ℕ} {q k : ℕ} {X : Obs n} :
    obsDegree (q+2*k) X ↔ obsDegree q X := by
  unfold obsDegree
  rw [pow_add,pow_mul]
  norm_num

/-- Source label parity and open-letter count are exactly conserved
mod two by every finite Gaussian pair contraction. -/
theorem contracted_degree {n : ℕ} {q k : ℕ} {X : Obs n}
    (h : obsDegree q X) : obsDegree (q+2*k) X :=
  obsDegree_pairs.mpr h

def RecordParity {n : ℕ} (w : CalibrationWord) (R : RootedOutputRecord n) : Prop :=
  ∀ U, obsDegree (labelCount w R.labels) (R.payload U)

theorem odd_record_no_scalar {n : ℕ} (w : CalibrationWord) (R : RootedOutputRecord n)
    (h : RecordParity w R) (ho : oddSubset w R.labels) : R.extracted=0 := by
  have hodd : Odd (labelCount w R.labels) := ho
  obtain ⟨k,hk⟩ := hodd
  have hdeg := h (flatConfig n)
  unfold obsDegree at hdeg
  rw [hk,pow_add,pow_mul] at hdeg
  norm_num at hdeg
  have hn : obsParity n (R.payload (flatConfig n)) = -R.payload (flatConfig n) := by
    simpa [neg_smul] using hdeg
  unfold RootedOutputRecord.extracted
  split
  · exact odd_augmentation_zero _ hn
  · rfl

/-- All original Local residual records keep their scalar-free odd
parity. No odd short scalar enters the exceptional packing. -/
theorem odd_residual_unchanged {n : ℕ} (w : CalibrationWord) (R : RootedOutputRecord n)
    (h : RecordParity w R) (ho : oddSubset w R.labels) :
    residualRecords [R]=[R] := by
  simp [residualRecords,odd_record_no_scalar w R h ho]

end
end ChargeCalibration

#print axioms ChargeCalibration.labelCount_disjoint_union
#print axioms ChargeCalibration.obsDegree_pairs
#print axioms ChargeCalibration.odd_record_no_scalar
