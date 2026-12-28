import XuGap.PointOperators
import XuGap.ContinuumSector
import XuGap.SpatialError

/-!
# Compressing the same continuum form at every real energy

In particular there is one bounded operator on H at the origin,
with the polynomial high-energy hypothesis for the scaled lift.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

def JointSpectrum.inside (e : ℝ) : S.resolution.smooth →ₗ[ℂ] S.resolution.smooth :=
  ((S.cut e).toLinearMap.domRestrict S.resolution.smooth).codRestrict S.resolution.smooth
    (fun _ => S.cut_smooth _ _)

theorem JointSpectrum.larger (e f : ℝ) (h : e ≤ f) : S.cut f * S.cut e = S.cut e :=
  ((S.cut_comm (energySymbol_bounded f) e).eq).trans (S.nested h)

def JointSpectrum.input (e : ℝ) :
    EnergyInput S.resolution.pieces (⌊e⌋₊+1) where
  includeBand := (S.cut e).toLinearMap.codRestrict S.resolution.smooth (S.cut_smooth e)
  outside k hk v := by
    let n := ⌊e⌋₊ + 1
    have hn : e ≤ (n:ℝ) := by simpa [n] using (Nat.lt_floor_add_one e).le
    have h : S.resolution.slice n (S.cut e v) = S.cut e v := by
      rw [← S.intervals _ (Nat.succ_pos _),← ContinuousLinearMap.mul_apply,S.larger _ _ hn]
    change S.resolution.band k (S.cut e v) = 0
    rw [← h,S.resolution.band_slice, if_neg (not_lt.mpr hk)]
  contract k v := by
    change ‖S.resolution.band k (S.cut e v)‖ ≤ ‖v‖
    exact ((S.resolution.band k).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (S.resolution.contract _)).trans
        ((S.cut_band e).apply v))

theorem JointSpectrum.include_twice {e f : ℝ} (h : e ≤ f) (v : H) :
    (S.input f).includeBand (S.cut e v) = (S.input e).includeBand v :=
  Subtype.ext (congrArg (fun A : H →L[ℂ] H => A v) (S.larger e f h))

variable [CompleteSpace H] {S : JointSpectrum H} (F : PointForm S.resolution.pieces)

def physicalPoint (e : ℝ) (x : Momentum) : H →L[ℂ] H :=
  F.op (S.input e) (S.input e) x

theorem physicalPoint_element (e : ℝ) (x : Momentum) (u v : H) :
    ⟪u,physicalPoint F e x v⟫_ℂ = F.read x ((S.input e).includeBand u)
      ((S.input e).includeBand v) :=
  F.op_element _ _ _ _ _

theorem physicalPoint_nested {e f : ℝ} (h : e ≤ f) (x : Momentum) :
    S.cut e * physicalPoint F f x * S.cut e = physicalPoint F e x := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← (S.cut_band e).hermitian,
    physicalPoint_element,physicalPoint_element,S.include_twice h,S.include_twice h]

theorem physicalPoint_cut (x : Momentum) :
    PointCompression S (fun e => physicalPoint F e x) :=
  fun _ _ => (physicalPoint_nested F le_rfl x).symm

def fieldDegree := 2 * (F.m+2)
def fieldConstant := 4 * F.C * 2^(fieldDegree F)

omit [CompleteSpace H] in
theorem fieldConstant_nonneg : 0 ≤ fieldConstant F := by
  have := F.nonneg
  unfold fieldConstant
  positivity

theorem physicalPoint_bound {e : ℝ} (he : 0 ≤ e) (x : Momentum) :
    ‖physicalPoint F e x‖ ≤ fieldConstant F * (1+e)^(fieldDegree F) := by
  have h := F.nonneg
  refine (F.op_bound (S.input e) (S.input e) x).trans ?_
  have hn : 1+((⌊e⌋₊+1:ℕ):ℝ) ≤ 2*(1+e) := by
    push_cast
    linarith [Nat.floor_le he]
  unfold fieldConstant fieldDegree
  rw [mul_assoc (4 * F.C),← pow_add,← two_mul, mul_assoc (4 * F.C) (2^_),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (by positivity)

#print axioms XuGap.JointSpectrum.larger
#print axioms XuGap.JointSpectrum.include_twice
#print axioms XuGap.physicalPoint_element
#print axioms XuGap.physicalPoint_nested
#print axioms XuGap.physicalPoint_cut
#print axioms XuGap.fieldConstant_nonneg
#print axioms XuGap.physicalPoint_bound

end XuGap
