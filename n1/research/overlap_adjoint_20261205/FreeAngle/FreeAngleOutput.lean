import FreeAngleFold
import FreeAngleBound

/-!
# Conjugation of the physical pair by one unitary alias map
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open Matrix
open XuGap.ActualNativeTorusLift (Torus)

theorem four_one (I J : Type) [DecidableEq I] [DecidableEq J] :
    four (1 : Matrix (I × Fin 4) (I × Fin 4) ℂ) 0 0
      (1 : Matrix (J × Fin 4) (J × Fin 4) ℂ) = 1 := by
  ext ⟨i|i,μ⟩ ⟨j|j,ν⟩ <;> simp [four,fromBlocks,Matrix.one_apply,Equiv.sumProdDistrib]

def jointWaves (l : ℕ) (p : Momentum) :=
  four (cellWaves l p) 0 0 (1 : Matrix (Unit × Fin 4) (Unit × Fin 4) ℂ)

def jointBand (l k : ℕ) (p : Momentum) :=
  four (spinDiagonal fun j => filled k (aliasPoint l p j)) 0 0
    (spinDiagonal fun _ : Unit => vacant (joinHalf l k) p)

def jointMask (l : ℕ) := diagKeep (fun i : Ambient (oddSide l) × Fin 4 => retained (oddSide l) i.1 i.2)

def jointRow (l : ℕ) (p : Momentum) :=
  jointMask l * four 1 (scalarLift (modeRow l p)ᴴ) (scalarLift (modeRow l p)) 1

theorem joint_left (l : ℕ) (p : Momentum) :
    (jointWaves l p)ᴴ * jointWaves l p = 1 := by
  rw [jointWaves,four_star,four_mul]
  simp only [conjTranspose_zero,conjTranspose_one,waves_left,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.mul_one,zero_add,add_zero,four_one]

theorem joint_right (l : ℕ) (p : Momentum) :
    jointWaves l p * (jointWaves l p)ᴴ = 1 := Matrix.mul_eq_one_comm.mp (joint_left l p)

theorem joint_self (l k : ℕ) (p : Momentum) :
    (jointBand l k p)ᴴ = jointBand l k p := by
  rw [jointBand,four_star,conjTranspose_zero,conjTranspose_zero,filled_self k (aliasPoint l p),
    vacant_self _ (fun _ : Unit => p)]

theorem joint_mask_commute (l : ℕ) (p : Momentum) :
    jointMask l * jointWaves l p = jointWaves l p * jointMask l := by
  ext ⟨i,μ⟩ ⟨j,ν⟩
  rw [jointMask,diagKeep,diagonal_mul,mul_diagonal]
  by_cases he : μ=ν
  · subst ν
    cases i <;> cases j <;>
      simp [jointWaves,four,fromBlocks,Equiv.sumProdDistrib,retained,mul_comm]
  · cases i <;> cases j <;>
      simp [jointWaves,four,fromBlocks,Equiv.sumProdDistrib,cellWaves,scalarLift,he,Matrix.one_apply]

theorem joint_projection (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    atPoint (pairBand (oddSide l) k (joinHalf l k)) (torusPoint p) * jointWaves l p =
      jointWaves l p * jointBand l k p := by
  rw [pairBand,point_four,jointWaves,jointBand,four_mul,four_mul]
  simp only [point_zero,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,add_zero,zero_add,
    fine_diagonal l k p hp,coarse_diagonal _ p hp]

theorem joint_transfer (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    atPoint (freeTransfer (smoothRow (oddSide l))) (torusPoint p) * jointWaves l p =
      jointWaves l p * jointRow l p := by
  rw [freeTransfer,atPoint_mul,point_mask,point_four,atPoint_one,atPoint_one,
    jointRow,Matrix.mul_assoc,←Matrix.mul_assoc (jointWaves _ _) (jointMask _),
    ←joint_mask_commute,Matrix.mul_assoc]
  change jointMask l * _ = _
  apply congrArg (jointMask l * ·)
  rw [jointWaves,four_mul,four_mul]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,add_zero,zero_add,
    smooth_aliases l p hp,smooth_adjoint l p hp]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.four_one
#print axioms XuGap.MagneticGrid.SignedCell.jointWaves
#print axioms XuGap.MagneticGrid.SignedCell.jointBand
#print axioms XuGap.MagneticGrid.SignedCell.jointMask
#print axioms XuGap.MagneticGrid.SignedCell.jointRow
#print axioms XuGap.MagneticGrid.SignedCell.joint_left
#print axioms XuGap.MagneticGrid.SignedCell.joint_right
#print axioms XuGap.MagneticGrid.SignedCell.joint_self
#print axioms XuGap.MagneticGrid.SignedCell.joint_mask_commute
#print axioms XuGap.MagneticGrid.SignedCell.joint_projection
#print axioms XuGap.MagneticGrid.SignedCell.joint_transfer

/-!
# Native coordinates for the full spin vector with its coarse component
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open Matrix
open XuGap.ActualNativeBandHaar (basisSpin)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply)
variable {I J K : Type}

def unpack (u : I → Spin) : I × Fin 4 → ℂ := fun i => u i.1 i.2

def combineVec (v : I × Fin 4 → ℂ) (w : J × Fin 4 → ℂ) : (I ⊕ J) × Fin 4 → ℂ :=
  fun i => Sum.elim (fun j => v (j,i.2)) (fun j => w (j,i.2)) i.1

def jointVec (u : I → Spin) (w : Spin) := combineVec (unpack u) (unpack fun _ : Unit => w)

theorem jointVec_onto (v : (I ⊕ Unit) × Fin 4 → ℂ) :
    ∃ (u : I → Spin) (w : Spin), jointVec u w = v := by
  refine ⟨fun i μ => v (Sum.inl i,μ),fun μ => v (Sum.inr (),μ),?_⟩
  funext ⟨i,μ⟩
  cases i <;> rfl

theorem jointVec_inj (u v : I → Spin) (w z : Spin) :
    jointVec u w = jointVec v z ↔ u=v ∧ w=z := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => by rw [h.1,h.2]⟩
  · funext i
    exact PiLp.ext fun μ => congrFun h (Sum.inl i,μ)
  · exact PiLp.ext fun μ => congrFun h (Sum.inr (),μ)

theorem four_apply [Fintype I] [Fintype J] (A : Matrix (I × Fin 4) (I × Fin 4) ℂ)
    (B : Matrix (I × Fin 4) (J × Fin 4) ℂ) (C : Matrix (J × Fin 4) (I × Fin 4) ℂ)
    (D : Matrix (J × Fin 4) (J × Fin 4) ℂ)
    (v : I × Fin 4 → ℂ) (w : J × Fin 4 → ℂ) :
    four A B C D *ᵥ combineVec v w =
      combineVec (A *ᵥ v + B *ᵥ w) (C *ᵥ v + D *ᵥ w) := by
  rw [four,submatrix_mulVec_equiv,fromBlocks_mulVec]
  funext ⟨i,μ⟩
  cases i <;> rfl

theorem spin_sum_entry {ι : Type} [Fintype ι] (v : ι → Spin) (μ : Fin 4) :
    (∑ i, v i) μ = ∑ i, v i μ := by
  change (EuclideanSpace.proj μ : Spin →L[ℂ] ℂ) (∑ i, v i) = _
  rw [map_sum]
  rfl

theorem spin_entry_sum (A : SOp) (v : Spin) (μ : Fin 4) :
    ∑ ν, entryCLM μ ν A * v ν = A v μ := by
  have he : (∑ ν : Fin 4, v ν • basisSpin ν) = v := by
    apply PiLp.ext
    intro i
    rw [spin_sum_entry]
    simp [basisSpin,PiLp.smul_apply,EuclideanSpace.single_apply,eq_comm]
  calc
    _ = A (∑ ν, v ν • basisSpin ν) μ := by
      rw [map_sum,spin_sum_entry]
      simp only [map_smul,PiLp.smul_apply,smul_eq_mul,entryCLM_apply,mul_comm]
    _ = _ := by rw [he]

theorem diagonal_apply [Fintype I] [DecidableEq I] (A : I → SOp) (v : I → Spin) :
    spinDiagonal A *ᵥ unpack v = unpack (fun i => A i (v i)) := by
  funext ⟨i,μ⟩
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simpa only [spinDiagonal,unpack,if_pos rfl] using spin_entry_sum (A i) (v i) μ
  · intro j _ hj
    simp [spinDiagonal,Ne.symm hj]

theorem scalar_apply [Fintype J] (A : Matrix I J ℂ) (v : J → Spin) :
    scalarLift A *ᵥ unpack v = unpack (fun i => collect (A i) v) := by
  funext ⟨i,μ⟩
  rw [mulVec,dotProduct,Fintype.sum_prod_type]
  simp [unpack,scalarLift,collect,spin_sum_entry,ite_mul,Finset.sum_ite_eq]

theorem joint_action (l k : ℕ) (p : Momentum) (u : Digit (oddSide l) → Spin) (w : Spin) :
    jointBand l k p *ᵥ jointVec u w =
      jointVec (fun j => filled k (aliasPoint l p j) (u j)) (vacant (joinHalf l k) p w) := by
  rw [jointBand,jointVec,four_apply,diagonal_apply,diagonal_apply,zero_mulVec,zero_mulVec,
    zero_add,add_zero]
  rfl

theorem mask_action (l : ℕ) (u : Digit (oddSide l) → Spin) (w : Spin) :
    jointMask l *ᵥ jointVec u w = jointVec (fun j => posSpin (u j)) (negSpin w) := by
  funext ⟨i,μ⟩
  rw [jointMask,diagKeep,mulVec_diagonal]
  cases i <;> simp [jointVec,combineVec,retained,unpack,pos_entry,neg_entry]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.unpack
#print axioms XuGap.MagneticGrid.SignedCell.combineVec
#print axioms XuGap.MagneticGrid.SignedCell.jointVec
#print axioms XuGap.MagneticGrid.SignedCell.jointVec_onto
#print axioms XuGap.MagneticGrid.SignedCell.jointVec_inj
#print axioms XuGap.MagneticGrid.SignedCell.four_apply
#print axioms XuGap.MagneticGrid.SignedCell.spin_sum_entry
#print axioms XuGap.MagneticGrid.SignedCell.spin_entry_sum
#print axioms XuGap.MagneticGrid.SignedCell.diagonal_apply
#print axioms XuGap.MagneticGrid.SignedCell.scalar_apply
#print axioms XuGap.MagneticGrid.SignedCell.joint_action
#print axioms XuGap.MagneticGrid.SignedCell.mask_action

/-!
# The two chiral outputs of the joint matrix, with their exact Hilbert norm
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open Matrix
open XuGap.ActualNativeBandHaar (basisSpin)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply)
variable {I J K : Type}

def vectorNorm [Fintype I] (x : I → ℂ) := ‖((WithLp.equiv 2 (I → ℂ)).symm x : EuclideanSpace ℂ I)‖

theorem vector_nonneg [Fintype I] (x : I → ℂ) : 0 ≤ vectorNorm x := norm_nonneg _

theorem vector_zero [Fintype I] {x : I → ℂ} (h : vectorNorm x ≤ 0) : x = 0 := by
  have hz := norm_eq_zero.mp (le_antisymm h (vector_nonneg _))
  exact (WithLp.equiv 2 (I → ℂ)).symm.injective hz

theorem vector_sq [Fintype I] (x : I → ℂ) : vectorNorm x ^ 2 = ∑ i, ‖x i‖^2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ) ((WithLp.equiv 2 (I → ℂ)).symm x)

theorem joint_square [Fintype I] (u : I → Spin) (w : Spin) :
    vectorNorm (jointVec u w)^2 = fiberNorm u ^ 2 + ‖w‖^2 := by
  rw [vector_sq,Fintype.sum_prod_type,Fintype.sum_sum_type,fiber_sq]
  have he (v : Spin) : ∑ μ, ‖v μ‖^2 = ‖v‖^2 := (PiLp.norm_sq_eq_of_L2 _ v).symm
  change (∑ i : I, ∑ μ, ‖u i μ‖^2) + (∑ _i : Unit, ∑ μ, ‖w μ‖^2) = _
  simp only [he,Fintype.sum_unique]

theorem joint_upper [Fintype I] (u : I → Spin) (w : Spin) :
    vectorNorm (jointVec u w) ≤ fiberNorm u + ‖w‖ := by
  apply le_of_sq_le_sq _ (add_nonneg (fiber_nonneg _) (norm_nonneg _))
  rw [joint_square]
  nlinarith [mul_nonneg (fiber_nonneg u) (norm_nonneg w)]

theorem joint_lower [Fintype I] (u : I → Spin) (w : Spin) :
    fiberNorm u ≤ vectorNorm (jointVec u w) ∧ ‖w‖ ≤ vectorNorm (jointVec u w) := by
  constructor
  · apply le_of_sq_le_sq _ (vector_nonneg _)
    rw [joint_square]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_of_sq_le_sq _ (vector_nonneg _)
    rw [joint_square]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem joint_output (l : ℕ) (p : Momentum) (u : Digit (oddSide l) → Spin) (w : Spin) :
    jointRow l p *ᵥ jointVec u w = jointVec (pushPlus l p u w) (pushMinus l p u w) := by
  rw [jointRow,←mulVec_mulVec,jointVec,four_apply,one_mulVec,one_mulVec,scalar_apply,scalar_apply]
  have ht : (fun i => collect ((modeRow l p)ᴴ i) (fun _ : Unit => w)) =
      fun i => coeffMode l p i • w := by
    funext i
    simp only [collect,Fintype.sum_unique,conjTranspose_apply,modeRow,coeff_real]
  rw [ht]
  change jointMask l *ᵥ jointVec (fun i => u i + coeffMode l p i • w)
    (collect (coeffMode l p) u + w) = _
  rw [mask_action]
  simp only [map_add,map_smul,collect,map_sum,pushPlus,pushMinus]
  rfl

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.vectorNorm
#print axioms XuGap.MagneticGrid.SignedCell.vector_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.vector_zero
#print axioms XuGap.MagneticGrid.SignedCell.vector_sq
#print axioms XuGap.MagneticGrid.SignedCell.joint_square
#print axioms XuGap.MagneticGrid.SignedCell.joint_upper
#print axioms XuGap.MagneticGrid.SignedCell.joint_lower
#print axioms XuGap.MagneticGrid.SignedCell.joint_output
