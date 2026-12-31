import VacuumShare.Size
import VacuumShare.Finite

/-! The row argument of TrialShift.ready before sign and twist. All unchanged fields come from the same anchored rows. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

variable {a b : ℕ} {A : ℝ}

theorem raw_frame (lat : Lattices F j l) (hK : 0 < K) (h0 : 0 < C)
    (hI : F.lo + 4*C ≤ F.hi)
    (size : PartitionSize S)
    (pa : 0 ≤ A) (base : ∀ N, usable S (l*K) K C a b A 0 N) :
    Frame (completed S (l*K) K C a b A) := by
  have hd := Nat.mul_pos lat.pos hK
  let G := usable S (l*K) K C a b A
  let u := anchor G K
  let y (i N) := (a+(u i N).1*1)*(l*K)
  let v (i N) := b+(u i N).2
  refine {
    R := S.pos
    lo := S.lo
    hi := S.hi
    C₁ := h0
    space := hI
    kpos := Nat.zero_lt_one
    volume_one := fun i => volume_ge_one lat S _
    volume_step := ?_
    size := live_size lat size base
    point := ?_
    magnetic := ?_
    smooth := ?_
    real := fun i N x hx => original_real S (y i N) (v i N) x hx
    ratio := ?_
    rate := ?_
    same := FirstPeriod.same (M := lane S (l*K) K C a b) G (lane_same lat)
    shift := live_shift h0 base }
  · intro i
    change 2 * S.L ((a+i*1)*(l*K))^4 ≤ S.L ((a+(i+1)*1)*(l*K))^4
    rw [Nat.mul_one, Nat.mul_one, ← Nat.add_assoc, Nat.succ_mul, volume_pow lat,
      volume_pow lat, pow_add, mul_pow, mul_comm]
    have o : (3 : ℝ)^1 ≤ 3^(l*K) := pow_le_pow_right₀ (by norm_num) hd
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : (2 : ℝ) ≤ (3^1)^4)
      (pow_le_pow_left₀ (by norm_num) o _)) (by positivity)
  · refine ⟨A, fun i N => ?_⟩
    obtain ⟨x,hx,_,m⟩ := live_price lat pa base i N
    exact ⟨x, by rw [abs_of_nonneg (S.lo.trans hx.1)]; exact hx.2.trans S.hi, m⟩
  · intro i N δ hδ
    change (S.model (l*K) K C).rat (y i N) (v i N) δ =
      (S.FP (y i N) (v i N) δ).re / (S.F (y i N) (v i N) δ).re
    rw [model_rat S hδ, S.F_eq _ _ δ hδ, S.FP_eq _ _ δ hδ, Complex.ofReal_re,
      Complex.ofReal_re, mul_div_mul_left _ _ (Real.exp_pos _).ne', (ZA_eq F δ _ _).2]
    rfl
  · refine ⟨A, fun i N => ?_⟩
    obtain ⟨x,hx,p,_⟩ := live_price lat pa base i N
    exact ⟨x,hx,p⟩
  · intro i N x hx
    exact original_smooth S (k := l*K) (K := K) (C₁ := C) (y i N) (v i N) x hx
  · obtain ⟨c,hc,D,H⟩ := F.rate
    refine ⟨c,hc,D,fun i N x hx z hz hxz => ?_⟩
    change c*(z-x) ≤ (S.b (y i N) (v i N) z).re - (S.b (y i N) (v i N) x).re ∧
      (S.b (y i N) (v i N) z).re - (S.b (y i N) (v i N) x).re ≤ D*(z-x)
    rw [S.b_eq _ _ x hx, S.b_eq _ _ z hz]
    exact H _ _ x hx z hz hxz

theorem raw_point (lat : Lattices F j l) (pa : 0 ≤ A)
    (base : ∀ N, usable S d K C a b A 0 N) : JointPoint (completed S d K C a b A) :=
  ⟨A,live_price lat pa base⟩

end VacuumShare

#print axioms VacuumShare.raw_frame
#print axioms VacuumShare.raw_point
