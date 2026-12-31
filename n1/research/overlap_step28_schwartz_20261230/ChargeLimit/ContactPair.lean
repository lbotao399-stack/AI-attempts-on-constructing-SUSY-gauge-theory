import ChargeLimit.ContactAnomaly

/-! A necessary local contact. The same-chirality two-letter
contraction holds over the vacuum even when that vacuum is zero. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

variable {cut : Lattice N} {V : GaugeField N} {j : ℤ}

lemma read_zero (cut : Lattice N) (V : GaugeField N) :
    reading cut V 0 = 0 := by rw [reading,mul_zero,map_zero]

lemma read_sum {ι : Type} [Fintype ι] (A : ι → Grassmann N) :
    reading cut V (∑ i, A i) = ∑ i, reading cut V (A i) := by
  simp only [reading,Finset.mul_sum,map_sum]

lemma read_smul (z : ℂ) (A : Grassmann N) :
    reading cut V (z • A) = z * reading cut V A := by
  rw [reading,reading,mul_smul_comm,map_smul,smul_eq_mul]

theorem axial_pair (hr : Paper.Regular V) (hj : latticeIndex cut V = 4*j)
    (p q : Component N) (h : quarter p * quarter q = -1) :
    reading cut V (gluino p * gluino q) = -C N q p * reading cut V 1 := by
  have r := anomalous cut V hr (gluino p * gluino q)
  rw [anomaly_one hj,one_mul,rotate_apply,map_mul (turn N),
    show turn N (gluino p) = _ from frame_gen quarter p,
    show turn N (gluino q) = _ from frame_gen quarter q,smul_mul_smul_comm,
    h,map_smul,wick_pair,read_smul] at r
  have add (X Y : Grassmann N) : reading cut V (X+Y) =
      reading cut V X + reading cut V Y := by simp only [reading,mul_add,map_add]
  rw [add,read_smul] at r
  linear_combination (-1/2 : ℂ) * r

theorem upper_pair (hr : Paper.Regular V) (hj : latticeIndex cut V = 4*j)
    (x : Lattice N) (a b : Fin 3) :
    reading cut V (gluino (x,0,a) * gluino (x,1,b)) =
      (if a = b then reading cut V 1 else 0) := by
  have e : quarter (N:=N) (x,0,a) * quarter (x,1,b) = -1 := by
    simp [quarter,chirality,Complex.I_mul_I]
  rw [axial_pair hr hj _ _ e]
  by_cases h : a = b <;> simp [C,onSpin,chargeConj,Matrix.one_apply,h,eq_comm]

def localPair (x : Lattice N) (i k : Fin 4) (U : GaugeField (N*2)) :=
  latticeField x U (.strength i k 0) * latticeField x U (.strength i k 1)

theorem local_pair (hr : Paper.Regular V) (hj : latticeIndex cut V = 4*j)
    (x : Lattice N) (i k : Fin 4) (U : GaugeField (N*2)) :
    reading cut V (localPair x i k U) =
      (∑ a, fieldStrength U x i k a ^ 2) * reading cut V 1 := by
  simp only [localPair,latticeField,Finset.sum_mul,Finset.mul_sum,read_sum,
    smul_mul_smul_comm,read_smul,upper_pair hr hj]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl,sq]
  · intro b _ hb
    rw [if_neg hb,mul_zero]
  exact fun hn => absurd (Finset.mem_univ a) hn

end ChargeLimit.Contact
