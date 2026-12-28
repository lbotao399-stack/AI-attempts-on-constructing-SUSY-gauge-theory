import XuGap.ActualSpectralPowerCore
import XuGap.GraphTime
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
def ActualWeakTimeChain (B : ℕ → H →L[ℂ] H) : Prop :=
  ∀ k (u v : T.resolution.smooth),
    ⟪(actualN T u:H),B k v⟫_ℂ = ⟪(u:H),B k (actualN T v)+B (k+1) v⟫_ℂ

def actualTimeEnergyColumn (B : ℕ → H →L[ℂ] H) : ℕ → ℕ → T.resolution.smooth → H
  | 0,k,v => B k v
  | m+1,k,v => actualTimeEnergyColumn B m k (actualN T v)+actualTimeEnergyColumn B m (k+1) v

def actualCutCore (n : ℕ) (z : H) : T.resolution.smooth :=
  ⟨T.cut n z,(actualEnergyCut T).domain n (Nat.cast_nonneg n) z⟩

theorem actualCutCore_comm (n : ℕ) (z : T.resolution.smooth) :
    actualN T (actualCutCore T n z) = actualCutCore T n (actualN T z) := by
  apply Subtype.ext
  change T.cut n (z:H)+(actualEnergyGenerator T (actualCutCore T n z):H) =
    T.cut n ((z:H)+(actualEnergyGenerator T z:H))
  rw [map_add,(actualEnergyCut T).reduce n (Nat.cast_nonneg n) z]
  rfl

theorem actualWeakTimeChain_project (B : ℕ → H →L[ℂ] H) (h : ActualWeakTimeChain T B)
    (n k : ℕ) (v : T.resolution.smooth) :
    actualN T (actualCutCore T n (B k v)) =
      actualCutCore T n (B k (actualN T v)+B (k+1) v) := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply T.resolution.dense.eq_zero_of_inner_right (𝕜:=ℂ)
  intro u
  rw [inner_sub_right,sub_eq_zero]
  change ⟪(u:H),(actualN T (actualCutCore T n (B k v)):H)⟫_ℂ =
    ⟪(u:H),T.cut n (B k (actualN T v)+B (k+1) v)⟫_ℂ
  have hs := actualN_symmetric T u (actualCutCore T n (B k v))
  change ⟪(actualN T u:H),T.cut n (B k v)⟫_ℂ =
    ⟪(u:H),(actualN T (actualCutCore T n (B k v)):H)⟫_ℂ at hs
  rw [← hs,← (actualEnergyCut T).hermitian n (Nat.cast_nonneg n),
    ← (actualEnergyCut T).hermitian n (Nat.cast_nonneg n)]
  change ⟪(actualCutCore T n (actualN T u):H),B k v⟫_ℂ =
    ⟪(actualCutCore T n u:H),B k (actualN T v)+B (k+1) v⟫_ℂ
  rw [← actualCutCore_comm]
  exact h k _ v

theorem actualWeakTimeChain_powers (B : ℕ → H →L[ℂ] H) (h : ActualWeakTimeChain T B)
    (n m k : ℕ) (v : T.resolution.smooth) :
    ((actualN T)^m) (actualCutCore T n (B k v)) =
      actualCutCore T n (actualTimeEnergyColumn T B m k v) := by
  induction m generalizing k v with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ,Module.End.mul_apply,actualWeakTimeChain_project T B h,actualTimeEnergyColumn]
    have he (a b : H) : actualCutCore T n (a+b) = actualCutCore T n a+actualCutCore T n b := by
      apply Subtype.ext
      exact map_add (T.cut n) a b
    rw [he,map_add,ih,ih,← he]

theorem actualWeakTimeBand_power (m j : ℕ) (v : T.resolution.smooth) :
    (1+(j:ℝ))^m * ‖T.resolution.band j v‖ ≤
      ‖T.resolution.band j (((actualN T)^m) v)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (actualN T),Module.End.mul_apply,pow_succ']
    have h := actualEnergy_band_weighted_norm T (((actualN T)^m) v) j
    have hs : (1+(j:ℝ))*‖T.resolution.band j (((actualN T)^m) v)‖ ≤
      ‖T.resolution.band j (actualN T (((actualN T)^m) v))‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow]
      exact h
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans hs

theorem actualWeakTimeChain_preserves (B : ℕ → H →L[ℂ] H) (h : ActualWeakTimeChain T B)
    (k : ℕ) (v : T.resolution.smooth) : B k v ∈ T.resolution.smooth := by
  intro m
  refine ⟨‖actualTimeEnergyColumn T B m k v‖,fun j => ?_⟩
  let n := j+1
  have hb (z : H) : T.resolution.band j (T.cut n z) = T.resolution.band j z := by
    rw [← ContinuousLinearMap.mul_apply]
    change (T.read (sliceSymbol j)*T.read (energySymbol n)) z = _
    rw [← T.mul (slice_bounded j) (energySymbol_bounded _)]
    change T.read (fun p => sliceSymbol j p*energySymbol n p) z = T.read (sliceSymbol j) z
    apply congrArg (fun f => T.read f z)
    funext p
    by_cases hp : p.1 ≤ (j:ℝ)+1 <;> simp [sliceSymbol,energySymbol,hp,n]
  have hh := actualWeakTimeBand_power T m j (actualCutCore T n (B k v))
  rw [actualWeakTimeChain_powers T B h] at hh
  change (1+(j:ℝ))^m * ‖T.resolution.band j (T.cut n (B k v))‖ ≤
    ‖T.resolution.band j (T.cut n (actualTimeEnergyColumn T B m k v))‖ at hh
  rw [hb,hb] at hh
  exact hh.trans ((T.resolution.band j).le_of_opNorm_le (T.resolution.contract j) _ |>.trans_eq (one_mul _))

def actualWeakTimeAct (B : ℕ → H →L[ℂ] H) (h : ActualWeakTimeChain T B) (k : ℕ) :
    Module.End ℂ T.resolution.smooth :=
  ((B k).toLinearMap.domRestrict T.resolution.smooth).codRestrict _
    (actualWeakTimeChain_preserves T B h k)

theorem actualWeakTimeAct_diff (B : ℕ → H →L[ℂ] H) (h : ActualWeakTimeChain T B)
    (k : ℕ) (v : T.resolution.smooth) :
    actualN T (actualWeakTimeAct T B h k v) =
      actualWeakTimeAct T B h k (actualN T v)+actualWeakTimeAct T B h (k+1) v := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply T.resolution.dense.eq_zero_of_inner_right (𝕜:=ℂ)
  intro u
  rw [inner_sub_right,sub_eq_zero]
  have hs := actualN_symmetric T u (actualWeakTimeAct T B h k v)
  change ⟪(actualN T u:H),B k v⟫_ℂ =
    ⟪(u:H),(actualN T (actualWeakTimeAct T B h k v):H)⟫_ℂ at hs
  change ⟪(u:H),(actualN T (actualWeakTimeAct T B h k v):H)⟫_ℂ =
    ⟪(u:H),B k (actualN T v)+B (k+1) v⟫_ℂ
  rw [← hs]
  exact h k u v

theorem actualWeakTimeAct_commutator (B : ℕ → H →L[ℂ] H) (h : ActualWeakTimeChain T B)
    (k : ℕ) : gradedAction (actualN T) false (actualWeakTimeAct T B h k) =
      actualWeakTimeAct T B h (k+1) := by
  ext v
  rw [gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    actualWeakTimeAct_diff T B h]
  rw [Submodule.coe_sub,Submodule.coe_add]
  abel

theorem actualWeakTimeAct_contraction (B : ℕ → H →L[ℂ] H) (h : ActualWeakTimeChain T B) :
    SmoothContraction (actualN T) (actualWeakTimeAct T B h 0) := by
  have he (k : ℕ) : ((gradedAction (actualN T) false)^k) (actualWeakTimeAct T B h 0) =
      actualWeakTimeAct T B h k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Module.End.mul_apply,ih,actualWeakTimeAct_commutator]
  intro k
  refine ⟨‖B k‖,norm_nonneg _,fun v => ?_⟩
  rw [he]
  exact (B k).le_opNorm v

#print axioms XuGap.actualWeakTimeAct_diff
#print axioms XuGap.actualWeakTimeAct_commutator
#print axioms XuGap.actualWeakTimeAct_contraction
#print axioms XuGap.actualCutCore_comm
#print axioms XuGap.actualWeakTimeChain_project
#print axioms XuGap.actualWeakTimeChain_powers
#print axioms XuGap.actualWeakTimeBand_power
#print axioms XuGap.actualWeakTimeChain_preserves
end XuGap
