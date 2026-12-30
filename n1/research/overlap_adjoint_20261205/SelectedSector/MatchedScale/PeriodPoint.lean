import SelectedSector.StripReturn
import SelectedSector.ThermalStart
import XuGap.ActualU03StrideVolume948

/-! November (123.2), (123.5), (123.6), on the original overlap disk.
Use the period induction at depths N + K n starting at arbitrary N. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open Metric LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

variable {fam : CouplingFamily} {S : Disk fam} {k K : ℕ}

open ActualU03VolumeInduction948 ActualU03StrideVolume948

def periodTransfer (S : Disk fam) (k K : ℕ) (η : ℝ) : Prop :=
  ∀ i N y, y ∈ Icc (-(1/8):ℝ) (1/8) → ∃ t ∈ Icc (-(1/4):ℝ) (1/4),
    Real.exp (-η * S.L (i+k)^4) * ‖S.F i (N+K) ↑(S.R*y)‖ ≤
      ‖S.F (i+k) N ↑(S.R*t)‖

theorem period_point {η : ℝ} (hk : 0 < k) (lo : fam.lo = 0)
    (lat : ∀ i, S.L i = 3^i) (size : PartitionSize S)
    (twist : TwistBound S) (small : SmallBoxes S k) (step : periodTransfer S k K η) :
    OnePoint S := by
  obtain ⟨A₀,h₀⟩ := thermal_start twist small
  obtain ⟨M,hM⟩ := size
  let q : ℝ := ((3:ℝ)^k)^4
  have hq : 4 ≤ q := by
    have hp : (3:ℝ)^1 ≤ (3:ℝ)^k := pow_le_pow_right₀ (by norm_num) hk
    exact le_trans (by norm_num : (4:ℝ) ≤ ((3:ℝ)^1)^4)
      (pow_le_pow_left₀ (by norm_num) hp 4)
  have hq' : 0 < q := by linarith only [hq]
  have he : 1/q < 1-Real.log 4/Real.log 7 :=
    lt_of_le_of_lt ((div_le_div_iff₀ hq' (by norm_num : (0:ℝ) < 4)).mpr
      (by linarith only [hq])) strip_fraction
  obtain ⟨A,hA,_,hs,hm⟩ := deficit_choice _ q M η A₀ he
  have pos (i : ℕ) : 0 < S.L i ^ 4 := pow_pos (side_pos _ i) _
  have vol (i : ℕ) : S.L (i+k)^4 = q*S.L i ^ 4 := by
    rw [lat,lat,pow_add,mul_pow,mul_comm]
  refine ⟨A,?_⟩
  intro i N
  let D := fun j n (y : ℝ) => ‖S.F j (N+K*n) ↑(S.R*y)‖
  have hp := stride_period_lower D (fun j => S.L j ^ 4) k q _ M η A
    hk hq' pos vol hm (by
      intro j hj n
      refine ⟨0,by constructor <;> norm_num,?_⟩
      simpa only [D,lo,mul_zero,abs_norm] using h₀ A hA j hj (N+K*n)) (by
      intro j n y hy
      simpa only [D,Nat.mul_succ,← Nat.add_assoc,abs_norm] using step j (N+K*n) y hy) (by
      intro j n h
      simp only [D,abs_norm] at h ⊢
      exact strip_return _ S.pos (hM j _).1 (fun z hz => ((hM j _).2.2 z hz).1) h
        (pos j).le hs)
  obtain ⟨y,hy,h⟩ := hp i 0
  refine ⟨S.R*y,?_,?_⟩
  · rw [abs_mul,abs_of_pos S.pos,div_eq_mul_one_div S.R 8]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) S.pos.le
  · simpa only [D,mul_zero,add_zero,abs_norm,neg_mul] using h

#print axioms XuGap.SelectedSector.periodTransfer
#print axioms XuGap.SelectedSector.period_point
end XuGap.SelectedSector
