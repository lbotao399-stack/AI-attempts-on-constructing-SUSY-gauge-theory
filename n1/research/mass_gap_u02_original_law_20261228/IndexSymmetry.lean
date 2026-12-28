import XuGap.IndexSector
import XuGap.OriginalSymmetry

/-!
# Gauge invariance of the actual index on active configurations
-/

noncomputable section
open Matrix Module
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

theorem originalRotation_charge (G : Site n → SU2) :
    Commute (originalRotation G) charge := by
  obtain ⟨g,rfl⟩ := tupleRotation_onto G
  rw [originalRotation_tuple,tupleSpin_charge]
  exact (fullGauge_charge g).map (tupleOp n)

theorem originalRotation_chir (G : Site n → SU2) :
    Commute (originalRotation G) chir := by
  obtain ⟨g,rfl⟩ := tupleRotation_onto G
  rw [originalRotation_tuple,tupleSpin_chir]
  exact (fullGauge_liftSpin g boxChir).map (tupleOp n)

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem originalChange_dirac (G : Site r.geometry.n → SU2) (h : originalActive r U) :
    r.actualD (originalChange G U) * originalRotation G = originalRotation G * r.actualD U := by
  have he := congrArg (fun A => originalRotation G * A)
    (originalChange_majorana G U (β := r.beta) h masslessTuning)
  dsimp only at he
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp
    (originalRotation_orthogonal G),one_mul,ActualFiniteSU2OverlapU01.majoranaMatrix,
    ActualFiniteSU2OverlapU01.majoranaMatrix,← Matrix.mul_assoc _ charge,
    (originalRotation_charge G).eq,Matrix.mul_assoc,Matrix.mul_assoc] at he
  have hd := congrArg (fun A => chargeᵀ * A) he
  dsimp only at hd
  rw [← Matrix.mul_assoc,tuple_charge_orthogonal,one_mul,
    ← Matrix.mul_assoc _ charge,tuple_charge_orthogonal,one_mul] at hd
  exact hd

theorem originalIndex_invariant (G : Site r.geometry.n → SU2) (h : originalActive r U) :
    originalIndex r (originalChange G U) = originalIndex r U := by
  have ht : originalActive r (originalChange G U) := by
    rwa [originalActive,originalChange_density]
  have he : chir * (1-r.actualD (originalChange G U)) * originalRotation G =
      originalRotation G * (chir * (1-r.actualD U)) := by
    rw [Matrix.mul_assoc,sub_mul,one_mul,originalChange_dirac G h,
      ← Matrix.mul_assoc (originalRotation G) chir,(originalRotation_chir G).eq,
      Matrix.mul_assoc,mul_sub (originalRotation G),mul_one]
  suffices (originalIndex r (originalChange G U) : ℂ) = (originalIndex r U : ℂ) by
    exact_mod_cast this
  rw [← originalIndex_trace ht,← originalIndex_trace h]
  have hf := congrArg (fun A => ((originalRotation G)ᵀ * A).trace) he
  dsimp only at hf
  rw [← Matrix.mul_assoc,trace_mul_cycle,Matrix.mul_eq_one_comm.mp
    (originalRotation_orthogonal G),one_mul,← Matrix.mul_assoc,
    originalRotation_orthogonal,one_mul] at hf
  exact hf

theorem originalIndexSector_invariant (r : ActualU1FiniteRegulator)
    (G : Site r.geometry.n → SU2) (U : r.gaugeConfig) (k : ℤ) :
    originalChange G U ∈ originalIndexSector r k ↔ U ∈ originalIndexSector r k := by
  simp only [originalIndexSector,Set.mem_setOf_eq,originalActive,originalChange_density]
  apply and_congr_right
  intro h
  rw [originalIndex_invariant G (show originalActive r U from h)]

theorem chiral_counts_invariant (G : Site r.geometry.n → SU2) (h : originalActive r U) :
    finrank ℂ (plusZero r (originalChange G U)) = finrank ℂ (plusZero r U) ∧
    finrank ℂ (minusZero r (originalChange G U)) = finrank ℂ (minusZero r U) := by
  have hn := (originalSector_invariant r G U (actualU1Nullity r U)).mpr ⟨h,rfl⟩
  have hb := (originalIndex_split hn.1).symm.trans (hn.2.trans (originalIndex_split h))
  have hi := originalIndex_invariant G h
  unfold originalIndex at hi
  omega

end XuGap

#print axioms XuGap.originalRotation_charge
#print axioms XuGap.originalRotation_chir
#print axioms XuGap.originalChange_dirac
#print axioms XuGap.originalIndex_invariant
#print axioms XuGap.originalIndexSector_invariant
#print axioms XuGap.chiral_counts_invariant
