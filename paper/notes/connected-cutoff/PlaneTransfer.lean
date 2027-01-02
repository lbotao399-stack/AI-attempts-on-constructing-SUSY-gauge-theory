import PlaneSpin
import TimeFrame
import SeedSplit
import CloudTransfer

/-! # The seed, reference and two diagonal blocks of the physical generator

All operators act on the Pauli colour basis of Paper.Target. The projection
onto the positive half includes the first and last time slice of that half.
-/
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock YM.CF.Reflect
open scoped Matrix.Norms.L2Operator InnerProductSpace BoundedContinuousFunction ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (hN : Even N.val)

include hN in
theorem reflectionUnit_side :
    twist (reflectionUnit cut) (cutM (timeSide N)) = cutM (timeSide N)ᶜ := by
  rw [reflectionUnit_diagonal]
  apply congrArg
  ext p
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
  exact timeSide_mirror_iff hN p _ rfl

include hN in
theorem physical_seed_split :
    let P := cutM (timeSide N)
    seedR (referenceSet N) (physicalJ N) =
      theta (reflectionUnit cut) (seedR (referenceSet N) (P * physicalJ N * P)) +
        seedR (referenceSet N) (P * physicalJ N * P) :=
  seed_split (reflectionUnit_side cut hN) (reflectionUnit_reference cut)
    (reflectionUnit_pair cut) (timeSide_commute N realForm) (physicalJ_skew N)

include hN in
theorem physical_seed_cloud (D : Type*) [TopologicalSpace D] [Nonempty D] :
    BoundedContinuousFunction.const (D × D)
      (NormedSpace.exp (seedR (referenceSet N) (physicalJ N))) ∈
        Cloud (reflectionUnit cut) (timeSide N) D :=
  seed_cloud D (reflectionUnit_side cut hN) (reflectionUnit_reference cut)
    (reflectionUnit_pair cut) (timeSide_commute N realForm) (physicalJ_skew N)

variable (G X Y : GaugeField (N*2))

theorem half_fermionLinks (x : Lattice N) (i : Fin 4)
    (hx : (x 3).val < N.val/2)
    (hy : ((x + unitStep i : Lattice N) 3).val < N.val/2) :
    fermionLinks (splice G X Y) (x,i) = fermionLinks X (x,i) := by
  have hf : (fineSite x 3).val = 2*(x 3).val+1 := by
    apply ZMod.val_natCast_of_lt
    change 2*(x 3).val+1 < N.val*2
    omega
  have hn : (x 3).val+1 < N.val := by omega
  have hm : 0 < ((fineSite x + unitStep i : Lattice (N*2)) 3).val ∧
      ((fineSite x + unitStep i : Lattice (N*2)) 3).val < N.val := by
    by_cases ha : 3 = i
    · subst i
      simp only [unitStep,Pi.add_apply,Pi.single_eq_same] at hy ⊢
      have hw : (x 3 + 1).val = (x 3).val+1 := by
        have e := ZMod.val_natCast_of_lt hn
        rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at e
        exact e
      have hg : (fineSite x 3 + 1).val = (fineSite x 3).val+1 := by
        have hh : (fineSite x 3).val + 1 < (N*2 : ℕ+).val := by
          change (fineSite x 3).val+1 < N.val*2
          omega
        have e := ZMod.val_natCast_of_lt hh
        rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at e
        exact e
      omega
    · simp only [unitStep,Pi.add_apply,Pi.single_apply,if_neg ha,add_zero]
      omega
  have ha : (fineSite x,i) ∈ positiveEdges N := by
    simp only [mem_positiveEdges]
    split <;> omega
  have hb : (fineSite x + unitStep i,i) ∈ positiveEdges N := by
    simp only [mem_positiveEdges]
    split <;> omega
  exact congrArg₂ (· * ·) (splice_positive G X Y ha) (splice_positive G X Y hb)

theorem half_hopping (i : Fin 4) :
    let P := cutM (timeSide N)
    P * hopping cut (fermionLinks (splice G X Y)) i * P =
      P * hopping cut (fermionLinks X) i * P := by
  dsimp only
  ext p q
  simp only [cutM,Matrix.diagonal_mul,Matrix.mul_diagonal,mem_timeSide,hopping,Matrix.of_apply]
  by_cases hx : (p.1 3).val < N.val/2
  · by_cases hy : (q.1 3).val < N.val/2
    · by_cases e : p.1 + unitStep i = q.1
      · have h := half_fermionLinks G X Y p.1 i hx (by rwa [e])
        rw [h]
      simp only [if_neg e,mul_zero,zero_mul]
    simp only [if_neg hy,mul_zero]
  simp only [if_neg hx,zero_mul]

theorem half_wilson :
    let P := cutM (timeSide N)
    P * hermitianWilson cut (fermionLinks (splice G X Y)) * P =
      P * hermitianWilson cut (fermionLinks X) * P := by
  intro P
  have hs (A : Op (Fin 4)) (B : FieldOp N) : P * (onSpin A * B) * P =
      onSpin A * (P * B * P) := by
    rw [← mul_assoc P,(timeSide_commute N A).eq]
    simp only [P,mul_assoc]
  have he (i : Fin 4) : P * star (hopping cut (fermionLinks (splice G X Y)) i) * P =
      P * star (hopping cut (fermionLinks X) i) * P := by
    have e := congrArg star (half_hopping cut G X Y i)
    simpa only [star_mul,(cutM_idp (timeSide N)).isSelfAdjoint.star_eq,mul_assoc] using e
  have hf (i : Fin 4) : P * hopping cut (fermionLinks (splice G X Y)) i * P =
      P * hopping cut (fermionLinks X) i * P := half_hopping cut G X Y i
  rw [hermitianWilson,hermitianWilson,hs,hs]
  simp only [wilson,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,mul_sub,sub_mul,
    smul_mul_assoc,mul_smul_comm,hs,hf,he]

theorem physical_wilson_self (U : GaugeField N) : IsSelfAdjoint (hermitianWilson cut U) := by
  rw [← hermitian_is]
  exact WilsonFrame.selfadjoint _

include hN in
theorem physical_generator :
    let P := cutM (timeSide N)
    let Q := cutM (timeSide N)ᶜ
    let H := hermitianWilson cut (fermionLinks (splice G X Y))
    dg H = theta (reflectionUnit cut) (dg (P * hermitianWilson cut (fermionLinks Y) * P)) +
      dg (P * hermitianWilson cut (fermionLinks X) * P) +
      (dg (Q * H * P) + dg (star (Q * H * P))) := by
  intro P Q H
  let K := hermitianWilson cut (fermionLinks (splice G Y X))
  have hr : twist (reflectionUnit cut) K = -H := by
    unfold K H
    rw [← splice_mirror,reflectionUnit_wilson]
  have he : star P = P := (cutM_idp _).isSelfAdjoint
  have hx : star Q = Q := (cutM_idp _).isSelfAdjoint
  have hv : star H = H := physical_wilson_self cut _
  have hk : star K = K := physical_wilson_self cut _
  have hs : twist (reflectionUnit cut) P = Q := reflectionUnit_side cut hN
  have hz : (P*K*P).trace = 0 := wilson_trace_timeSide cut _
  have hm : theta (reflectionUnit cut) (dg (P*K*P)) = dg (Q*H*Q) := by
    rw [theta_dg,hz,star_zero,zero_smul,star_mul,star_mul,he,hk,← mul_assoc,map_mul,map_mul,
      hr,hs,mul_neg,neg_mul,dg_neg,zero_sub,neg_neg]
  have h₁ : P*K*P = P*hermitianWilson cut (fermionLinks Y)*P := half_wilson cut G Y X
  have h₂ : P*H*P = P*hermitianWilson cut (fermionLinks X)*P := half_wilson cut G X Y
  rw [← h₁,← h₂,hm,← dg_add,← dg_add,← dg_add,star_mul,star_mul,he,hx,hv]
  apply congrArg
  rw [show Q = 1-P from dim_cut _]
  noncomm_ring

end
end Paper.Reflection
