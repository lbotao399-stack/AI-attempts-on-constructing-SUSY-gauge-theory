import FermionExterior
import HeldUpper
import TileProduct
import TileInside
import XuGap.ActualU1SourceWellDefinedU01

/-!
# The filled plus vacuum and the signed spin columns at every lattice site
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Site Slot spinJ)
open XuGap.MagneticFock947
open Submodule
variable {n : ℕ}

def modeIndex (i : Slot n) : Slot n :=
  (i.1,Equiv.swap 0 1 i.2.1,i.2.2)

theorem modeIndex_injective : Function.Injective (modeIndex (n:=n)) := by
  have h : Function.Involutive (modeIndex (n:=n)) := by
    intro i
    simp [modeIndex]
  exact h.injective

def basisMode (i : Slot n) := fieldUnit (i.1,i.2.2) i.2.1

def signedMode (i : Slot n) :=
  if i.2.1 = 1 then -basisMode (modeIndex i) else basisMode (modeIndex i)

theorem basis_inner (i j : Slot n) :
    ⟪basisMode i,basisMode j⟫_ℂ = if i = j then 1 else 0 := by
  rw [basisMode,basisMode,unit_entry]
  change star ((Pi.single i (1:ℂ) : Slot n → ℂ) j) = _
  by_cases h : i = j
  · subst j
    simp
  rw [Pi.single_eq_of_ne (Ne.symm h),star_zero,if_neg h]

theorem signed_inner (i j : Slot n) :
    ⟪signedMode i,signedMode j⟫_ℂ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [signedMode]
    split_ifs <;> simp only [inner_neg_left,inner_neg_right,basis_inner,if_pos rfl,ite_true,neg_neg]
  have q := modeIndex_injective.ne h
  unfold signedMode
  split_ifs <;> simp only [inner_neg_left,inner_neg_right,basis_inner,if_neg q,if_neg h,neg_zero]

def X (i : Slot n) : State n →ₗ[ℂ] State n :=
  if i.2.1 < 2 then insertField (signedMode i) else eraseField (signedMode i)

def Y (i : Slot n) : State n →ₗ[ℂ] State n :=
  if i.2.1 < 2 then eraseField (signedMode i) else insertField (signedMode i)

theorem X_plus (i : RootColor n) (s : Fin 2) (v : State n) :
    X (i.1,Fin.castLE (by decide : 2 ≤ 4) s,i.2) v = plusX i s v := by
  fin_cases s
  · rw [plusX,Fin.sum_univ_two]
    change insertField (fieldUnit i 1) v =
      (0:ℂ) • insertField (fieldUnit i 0) v + (1:ℂ) • insertField (fieldUnit i 1) v
    rw [zero_smul,zero_add,one_smul]
  rw [plusX,Fin.sum_univ_two]
  change insertField (-fieldUnit i 0) v =
    (-1:ℂ) • insertField (fieldUnit i 0) v + (0:ℂ) • insertField (fieldUnit i 1) v
  rw [zero_smul,add_zero,← insert_scale,neg_one_smul]

theorem X_minus (i : Slot n) (a : ¬i.2.1 < 2) : X i = eraseField (basisMode i) := by
  rcases i with ⟨x,j,k⟩
  change ¬j < 2 at a
  fin_cases j <;> first | rfl | exact (a (by decide)).elim

theorem unit_plus_slot (i : Slot n) (a : i.2.1 < 2) : basisMode i ∈ physicalPlus n := by
  rw [physicalPlus_iff]
  intro x j
  have p : (x,(2:Fin 4),j) ≠ i := by
    intro e
    rw [←e] at a
    exact (lt_irrefl _) a
  have q : (x,(3:Fin 4),j) ≠ i := by
    intro e
    rw [←e] at a
    exact (by decide : ¬(3:Fin 4)<2) a
  change (Pi.single i (1:ℂ) : Slot n → ℂ) (x,2,j) = 0 ∧
    (Pi.single i (1:ℂ) : Slot n → ℂ) (x,3,j) = 0
  exact ⟨Pi.single_eq_of_ne p _,Pi.single_eq_of_ne q _⟩

theorem X_omega (i : Slot n) : X i (plusKet n) = 0 := by
  obtain ⟨_,r,e⟩ := plus_choice n
  rw [e]
  by_cases h : i.2.1 < 2
  · rw [X,if_pos h]
    apply roster_full
    have p : (modeIndex i).2.1 < 2 := by
      change Equiv.swap 0 1 i.2.1 < 2
      revert h
      generalize i.2.1 = j
      fin_cases j <;> decide
    unfold signedMode
    split_ifs
    · exact (physicalPlus n).neg_mem (unit_plus_slot _ p)
    exact unit_plus_slot _ p
  rw [X_minus i h]
  apply roster_empty
  rw [mem_orthogonal]
  intro u hu
  rw [basisMode,unit_entry]
  have p := ((physicalPlus_iff u).mp hu) i.1 i.2.2
  have q : i.2.1 = 2 ∨ i.2.1 = 3 := by omega
  rcases q with a|a
  · rw [a,p.1,star_zero]
  rw [a,p.2,star_zero]

theorem Y_adj (i : Slot n) (u v : State n) : ⟪Y i u,v⟫_ℂ = ⟪u,X i v⟫_ℂ := by
  unfold X Y
  split_ifs
  · exact erase_adjoint _ _ _
  exact insert_adjoint _ _ _

theorem Y_anti (n : ℕ) : exterior (Y (n:=n)) := by
  intro i j v
  unfold Y
  by_cases hi : i.2.1 < 2 <;> by_cases hj : j.2.1 < 2 <;> simp only [hi,hj,ite_true,ite_false]
  · exact erase_car _ _ _
  · have a : i ≠ j := fun e => hj (e ▸ hi)
    rw [field_car,signed_inner,if_neg a,zero_smul]
  · have a : j ≠ i := fun e => hi (e ▸ hj)
    rw [add_comm,field_car,signed_inner,if_neg a,zero_smul]
  exact insert_car _ _ _

theorem X_Y (i j : Slot n) (v : State n) :
    X i (Y j v) + Y j (X i v) = if i = j then v else 0 := by
  unfold X Y
  by_cases hi : i.2.1 < 2 <;> by_cases hj : j.2.1 < 2 <;> simp only [hi,hj,ite_true,ite_false] <;> split_ifs with h
  · subst j
    rw [add_comm,field_car,signed_inner,if_pos rfl,one_smul]
  · rw [add_comm,field_car,signed_inner,if_neg (Ne.symm h),zero_smul]
  · subst j
    contradiction
  · exact insert_car _ _ _
  · subst j
    contradiction
  · exact erase_car _ _ _
  · subst j
    rw [field_car,signed_inner,if_pos rfl,one_smul]
  rw [field_car,signed_inner,if_neg h,zero_smul]

def physical (n : ℕ) [NeZero n] : Frame (Slot n) (State n) :=
  ⟨plusKet n,X,Y,plus_unit n,X_omega,Y_adj,Y_anti n,X_Y⟩

theorem physical_size (n : ℕ) : finrank ℂ (State n) = 2^Fintype.card (Slot n) := by
  unfold State
  rw [grid_rank]
  simp [Occupation,fullCount,Fintype.card_fun]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.modeIndex_injective
#print axioms XuGap.MagneticGrid.Centered.basis_inner
#print axioms XuGap.MagneticGrid.Centered.signed_inner
#print axioms XuGap.MagneticGrid.Centered.X_plus
#print axioms XuGap.MagneticGrid.Centered.X_minus
#print axioms XuGap.MagneticGrid.Centered.unit_plus_slot
#print axioms XuGap.MagneticGrid.Centered.X_omega
#print axioms XuGap.MagneticGrid.Centered.Y_adj
#print axioms XuGap.MagneticGrid.Centered.Y_anti
#print axioms XuGap.MagneticGrid.Centered.X_Y
#print axioms XuGap.MagneticGrid.Centered.physical_size

/-!
# An exact dilation of an average of scaled coisometries
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Site Slot)
variable {α β : Type}
variable [Fintype ι] [Fintype τ] [Fintype α] [Nonempty α]
set_option maxRecDepth 4500

def meanRows (S : α → Matrix κ ι ℂ) : Matrix κ ι ℂ :=
  (Fintype.card α:ℂ)⁻¹ • ∑ a, S a

def stackRows (S : α → Matrix κ ι ℂ) : Matrix κ (α × ι) ℂ :=
  fun i p => ((Real.sqrt (Fintype.card α):ℂ))⁻¹ * S p.1 i p.2

omit [Nonempty α] in
theorem stack_prod (S : α → Matrix κ ι ℂ) (T : α → Matrix β ι ℂ) :
    stackRows S * (stackRows T).conjTranspose = meanRows (fun a => S a * (T a).conjTranspose) := by
  have h : ((Real.sqrt (Fintype.card α):ℂ))^2 = (Fintype.card α:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    stackRows,meanRows,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Finset.mul_sum,
    star_mul',star_inv₀,Complex.star_def,Complex.conj_ofReal]
  refine sum_congr rfl fun a _ => sum_congr rfl fun p _ => ?_
  rw [←h,←inv_pow]
  ring

omit [Fintype ι] in
theorem mean_const (P : Matrix κ ι ℂ) : meanRows (fun _ : α => P) = P := by
  have h : (Fintype.card α:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanRows,sum_const,card_univ,←Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ h]

theorem stack_gram [DecidableEq κ] {S : α → Matrix κ ι ℂ} {r : ℝ}
    (p : ∀ a, scaledRows (S a) r) : scaledRows (stackRows S) r := by
  unfold scaledRows at *
  rw [stack_prod]
  simp only [p,mean_const]

omit [Nonempty α] in
theorem stack_right [DecidableEq ι] (S : α → Matrix κ ι ℂ) :
    stackRows S * (stackRows (fun _ : α => (1:Matrix ι ι ℂ))).conjTranspose = meanRows S := by
  rw [stack_prod]
  simp

def wire [DecidableEq τ] (e : ι ↪ τ) : Matrix ι τ ℂ :=
  fun i j => if e i = j then 1 else 0

omit [Fintype ι] in
theorem wire_gram [DecidableEq ι] [DecidableEq τ] (e : ι ↪ τ) : scaledRows (wire e) 1 := by
  ext i j
  simp [Matrix.mul_apply,wire,Matrix.one_apply,eq_comm]

theorem room (ι : Type) [Fintype ι] : ∃ n : ℕ, 0 < n ∧ Nonempty (ι ↪ Slot n) := by
  let n := Fintype.card ι + 1
  have p : 0 < n := Nat.succ_pos _
  refine ⟨n,p,Function.Embedding.nonempty_of_card_le ?_⟩
  simp only [Slot,Site,Fintype.card_prod,Fintype.card_fin]
  have pn : 0 < n * (n * n) := by positivity
  exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right n pn).trans
    (Nat.le_mul_of_pos_right _ (by decide : 0 < 4 * 3)))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.stack_prod
#print axioms XuGap.MagneticGrid.Centered.mean_const
#print axioms XuGap.MagneticGrid.Centered.stack_gram
#print axioms XuGap.MagneticGrid.Centered.stack_right
#print axioms XuGap.MagneticGrid.Centered.wire_gram
#print axioms XuGap.MagneticGrid.Centered.room

/-!
# Contraction in every exterior degree for the actual mean matrix
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Slot)
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {α : Type} [Fintype α] [Nonempty α]
variable {S : Matrix κ ι ℂ} {r : ℝ}
set_option maxRecDepth 4500

def dilation (S : Matrix κ ι ℂ) (r : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ (A : Matrix κ (Slot k) ℂ) (B : Matrix ι (Slot k) ℂ),
    scaledRows A r ∧ scaledRows B 1 ∧ S = A * B.conjTranspose

omit [Fintype κ] in
theorem mean_dilation (P : α → Matrix κ ι ℂ)
    (h : ∀ a, scaledRows (P a) r) : dilation (meanRows P) r := by
  classical
  obtain ⟨k,hk,⟨e⟩⟩ := room (α × ι)
  let B : Matrix ι (α × ι) ℂ := stackRows (fun _ : α => (1:Matrix ι ι ℂ))
  have b : scaledRows B 1 := stack_gram (S:=fun _ : α => (1:Matrix ι ι ℂ))
    (fun _ => by simp [scaledRows])
  refine ⟨k,hk,stackRows P * wire e,B * wire e,?_,?_,?_⟩
  · simpa only [one_mul] using scaledRows.product _ _ (wire_gram e) (stack_gram h)
  · simpa only [one_mul] using scaledRows.product _ _ (wire_gram e) b
  have g : wire e * (wire e).conjTranspose = 1 := by
    simpa only [scaledRows,Complex.ofReal_one,one_smul] using wire_gram e
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (wire e),g,Matrix.one_mul]
  exact (stack_right P).symm

omit [Fintype κ] in
theorem scaled_dilation (q : scaledRows S r) : dilation S r := by
  have h := mean_dilation (fun _ : Unit => S) (fun _ => q)
  rwa [mean_const] at h

variable (F : Frame ι H) (G : Frame κ K)
    (si : finrank ℂ H = 2^Fintype.card ι) (sk : finrank ℂ K = 2^Fintype.card κ)
    [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

include si in
theorem dilation_norm (h : dilation S r) (p : r ≤ 1) (q : 0 ≤ r) (v : H) :
    ‖block F G sk S v‖ ≤ ‖v‖ := by
  obtain ⟨k,hk,A,B,a,b,rfl⟩ := h
  letI : NeZero k := ⟨hk.ne'⟩
  rw [←block_product F (physical k) G (physical_size k) sk B.conjTranspose,
    block_reverse F (physical k) si,Matrix.conjTranspose_conjTranspose]
  exact (block_le _ _ (physical_size k) _ _ a p q _).trans
    (pull_le _ _ (physical_size k) _ _ b le_rfl zero_le_one v)

theorem dilation_degree (h : dilation S r) (q : 0 ≤ r) (d : ℕ) (v : H) :
    ‖slice G sk d (block F G sk S v)‖ ≤ (Real.sqrt r)^d * ‖slice F si d v‖ := by
  obtain ⟨k,hk,A,B,a,b,rfl⟩ := h
  letI : NeZero k := ⟨hk.ne'⟩
  rw [←block_product F (physical k) G (physical_size k) sk B.conjTranspose]
  refine (slice_block_norm _ _ (physical_size k) _ _ a q d _).trans_eq ?_
  rw [slice_block F (physical k) si,block_reverse F (physical k) si,
    Matrix.conjTranspose_conjTranspose,slice_pull_norm _ _ (physical_size k) _ _ b zero_le_one,
    Real.sqrt_one,one_pow,one_mul]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.mean_dilation
#print axioms XuGap.MagneticGrid.Centered.scaled_dilation
#print axioms XuGap.MagneticGrid.Centered.dilation_norm
#print axioms XuGap.MagneticGrid.Centered.dilation_degree

/-!
# Increasing-coordinate transports stay in the physical cell
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot coord spinSeam)
variable {n m : ℕ} [NeZero n] [NeZero m]

def corner (x : Site n) (r : Site m) : ℕ → Site (n*m)
  | 0 => baseSite m x
  | j+1 => if h : j < 4 then
      axisSite (corner x r j) ⟨j,h⟩ (coord r ⟨j,h⟩).val else corner x r j

def tree (U : Config (n*m)) (x : Site n) (r : Site m) : ℕ → SU2
  | 0 => 1
  | j+1 => if h : j < 4 then tree U x r j *
      axisProduct U (corner x r j) ⟨j,h⟩ (coord r ⟨j,h⟩).val else tree U x r j

omit [NeZero n] [NeZero m] in
theorem width_lt (x : Site n) (i : Fin 4) {k : ℕ} (h : k < m) :
    m*(coord x i).val + k < n*m := by
  apply (Nat.add_lt_add_left h _).trans_le
  rw [←Nat.mul_succ,mul_comm n]
  exact Nat.mul_le_mul_left m (coord x i).isLt

theorem corner_coord (x : Site n) (r : Site m) (j : ℕ) (i : Fin 4) :
    (coord (corner x r j) i).val =
      m*(coord x i).val + if i.val < j then (coord r i).val else 0 := by
  induction j with
  | zero => simp [corner,base_coord]
  | succ j ih =>
    rw [corner]
    split_ifs with hj hi
    · rw [axis_coord]
      split_ifs with h
      · subst i
        rw [Fin.val_add,ih,Fin.val_natCast,Nat.add_mod_mod,if_neg (show ¬j < j from lt_irrefl _),add_zero,
          Nat.mod_eq_of_lt (width_lt x _ (coord r _).isLt)]
      rw [ih,if_pos (show i.val < j by
        have a : j ≠ i.val := fun hj => h (Fin.ext hj)
        omega)]
    · rw [axis_coord,if_neg (show (⟨j,hj⟩:Fin 4) ≠ i by
        intro h; subst i; exact hi (Nat.lt_succ_self _)),ih,if_neg (by omega)]
    · rw [ih,if_pos (by omega)]
    omega

theorem corner_end (x : Site n) (r : Site m) : corner x r 4 = tileGrid n m (x,r) := by
  apply (nativeIndex (n*m)).injective
  funext i
  change coord _ i = coord _ i
  exact Fin.ext (by rw [corner_coord,tile_val,if_pos i.isLt,add_comm])

theorem corner_seam (x : Site n) (r : Site m) (i : Fin 4) {k : ℕ}
    (h : k < (coord r i).val) :
    spinSeam (axisSite (corner x r i.val) i k) i = 1 := by
  have a := width_lt x i (show k+1 < m from lt_of_le_of_lt h (coord r i).isLt)
  have b : m*(coord x i).val + k < n*m := by omega
  rw [spinSeam,axis_coord,if_pos rfl,Fin.val_add,corner_coord,if_neg (lt_irrefl _),add_zero,
    Fin.val_natCast,Nat.add_mod_mod,Nat.mod_eq_of_lt b,if_neg (by omega)]

theorem axis_continuous (x : Site n) (i : Fin 4) (k : ℕ) :
    Continuous fun U : Config n => axisProduct U x i k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ih.mul (continuous_apply _)

theorem tree_continuous (x : Site n) (r : Site m) (j : ℕ) :
    Continuous fun U : Config (n*m) => tree U x r j := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    by_cases h : j < 4
    · simp only [tree,dif_pos h]
      exact ih.mul (axis_continuous _ _ _)
    simp only [tree,dif_neg h]
    exact ih

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.width_lt
#print axioms XuGap.MagneticGrid.Centered.corner_coord
#print axioms XuGap.MagneticGrid.Centered.corner_end
#print axioms XuGap.MagneticGrid.Centered.corner_seam
#print axioms XuGap.MagneticGrid.Centered.axis_continuous
#print axioms XuGap.MagneticGrid.Centered.tree_continuous

/-!
# Spin-blind SU(2) transport on any disjoint translates of a cell
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot adjColor liftSpin)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_unitaryR)
open XuGap.ActualU1SourceWellDefinedU01 (adjColor_continuous)
variable {n m : ℕ} [NeZero n] [NeZero m]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

variable (E : Site n × Site m ≃ Site (n*m)) (P : Site n → Site m → SU2)

def tiles (E : Site n × Site m ≃ Site (n*m)) (P : Site n → Site m → SU2) (w : ℝ) :
    Matrix (Slot n) (Slot (n*m)) ℂ := fun i j =>
  if i.1 = (E.symm j.1).1 ∧ i.2.1 = j.2.1 then
    (w:ℂ) * adMatrix (P (E.symm j.1).1 (E.symm j.1).2) i.2.2 j.2.2 else 0

omit [NeZero n] [NeZero m] in
theorem tiles_at (w : ℝ) (x : Site n) (r : Site m)
    (i : Slot n) (j : Fin 4) (k : Fin 3) :
    tiles E P w i (E (x,r),j,k) =
      if i.1 = x ∧ i.2.1 = j then (w:ℂ) * adMatrix (P x r) i.2.2 k else 0 := by
  simp only [tiles,Equiv.symm_apply_apply]

omit [NeZero n] [NeZero m] in
theorem tile_inner (w : ℝ) (r : Site m) (i j : Slot n) :
    (∑ x : Site n, ∑ p : Fin 4 × Fin 3, tiles E P w i (E (x,r),p) *
      star (tiles E P w j (E (x,r),p))) =
        if i=j then (w:ℂ)^2 else 0 := by
  rcases i with ⟨x,a,b⟩
  rcases j with ⟨y,c,d⟩
  rw [sum_eq_single x]
  · rw [Fintype.sum_prod_type,sum_eq_single a]
    · by_cases h : y=x ∧ c=a
      · obtain ⟨rfl,rfl⟩ := h
        have q := congrArg (fun M => M b d) (adjoint_unitaryR (P y r))
        simp only [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] at q
        simp only [tiles_at,and_self,ite_true,Prod.mk.injEq,true_and,star_mul',
          Complex.star_def,Complex.conj_ofReal]
        rw [show (if b=d then (w:ℂ)^2 else 0) = (w:ℂ)^2 * (if b=d then 1 else 0)
              by split <;> simp,←q,Finset.mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [Complex.star_def]
        ring
      have h' : (x,a,b) ≠ (y,c,d) := by
        intro e
        simp only [Prod.mk.injEq] at e
        exact h ⟨e.1.symm,e.2.1.symm⟩
      rw [if_neg h']
      exact sum_eq_zero fun k _ => by rw [tiles_at E P w x r (y,c,d),if_neg h,star_zero,mul_zero]
    · intro l _ h
      exact sum_eq_zero fun k _ => by rw [tiles_at,if_neg (fun e => h e.2.symm),zero_mul]
    simp
  · intro z _ h
    apply sum_eq_zero
    rintro ⟨l,k⟩ _
    rw [tiles_at,if_neg (fun e => h e.1.symm),zero_mul]
  simp

omit [NeZero n] [NeZero m] in
theorem tiles_gram (w : ℝ) :
    scaledRows (tiles E P w) ((m:ℝ)^4*w^2) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply,smul_eq_mul]
  let f := fun y : Site (n*m) => ∑ p : Fin 4 × Fin 3,
    tiles E P w i (y,p) * star (tiles E P w j (y,p))
  rw [Fintype.sum_prod_type]
  change (∑ y, f y) = _
  rw [←Equiv.sum_comp (E) f,Fintype.sum_prod_type,sum_comm]
  simp only [f,tile_inner,sum_const,card_univ,nsmul_eq_mul]
  have c : Fintype.card (Site m) = m^4 := by simp [Site]; ring
  rw [c]
  split <;> simp

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.tiles_at
#print axioms XuGap.MagneticGrid.Centered.tile_inner
#print axioms XuGap.MagneticGrid.Centered.tiles_gram

/-!
# A real SU(2) tree average on every lattice site
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot adjColor liftSpin)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_unitaryR)
open XuGap.ActualU1SourceWellDefinedU01 (adjColor_continuous)
variable {n m : ℕ} [NeZero n] [NeZero m]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

def paths (U : Config (n*m)) (y : Site (n*m)) :=
  tree U ((tileGrid n m).symm y).1 ((tileGrid n m).symm y).2 4

def average (n m : ℕ) [NeZero n] [NeZero m] (U : Config (n*m)) (w : ℝ) :
    Matrix (Slot n) (Slot (n*m)) ℂ := fun i j =>
  if i.1 = ((tileGrid n m).symm j.1).1 ∧ i.2.1 = j.2.1 then
    (w:ℂ) * adMatrix (paths (n:=n) (m:=m) U j.1) i.2.2 j.2.2 else 0

theorem average_tree (U : Config (n*m)) (w : ℝ) (x : Site n) (r : Site m)
    (i : Slot n) (j : Fin 4) (k : Fin 3) :
    average n m U w i (tileGrid n m (x,r),j,k) =
      if i.1 = x ∧ i.2.1 = j then (w:ℂ) * adMatrix (tree U x r 4) i.2.2 k else 0 := by
  simp only [average,paths,Equiv.symm_apply_apply]

theorem average_continuous (w : ℝ) (i : Slot n) (j : Slot (n*m)) :
    Continuous fun U : Config (n*m) => average n m U w i j := by
  unfold average adMatrix paths
  split_ifs
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((adjColor_continuous _ _).comp (tree_continuous _ _ _)))
  exact continuous_const

theorem average_real (U : Config (n*m)) (w : ℝ) :
    (average n m U w).conjTranspose = (average n m U w).transpose := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,average,adMatrix]
  split_ifs <;> simp

theorem average_gram (U : Config (n*m)) (w : ℝ) :
    scaledRows (average n m U w) ((m:ℝ)^4*w^2) :=
  tiles_gram (tileGrid n m) (fun x r => tree U x r 4) w

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.average_tree
#print axioms XuGap.MagneticGrid.Centered.average_continuous
#print axioms XuGap.MagneticGrid.Centered.average_real
#print axioms XuGap.MagneticGrid.Centered.average_gram

/-!
# The physical spin intertwiner and the transported source contact
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot adjColor liftSpin chargeSpin chir charge)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
variable {n m : ℕ} [NeZero n] [NeZero m]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

omit [NeZero n] in
theorem lift_left {τ : Type} (B : Matrix (Slot n) τ ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (i : Slot n) (j : τ) :
    (liftSpin (n:=n) A * B) i j = ∑ s, A i.2.1 s * B (i.1,s,i.2.2) j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single i.1]
  · rw [Fintype.sum_prod_type]
    simp [liftSpin]
  · intro y _ h
    exact sum_eq_zero fun k _ => by simp [liftSpin,Ne.symm h]
  simp

omit [NeZero n] in
theorem lift_right {τ : Type} (B : Matrix τ (Slot n) ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (i : τ) (j : Slot n) :
    (B * liftSpin (n:=n) A) i j = ∑ s, B i (j.1,s,j.2.2) * A s j.2.1 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single j.1]
  · rw [Fintype.sum_prod_type]
    simp [liftSpin]
  · intro y _ h
    exact sum_eq_zero fun k _ => by simp [liftSpin,h]
  simp

theorem spin_transport (U : Config (n*m)) (w : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    liftSpin (n:=n) A * average n m U w = average n m U w * liftSpin (n:=n*m) A := by
  ext i j
  rw [lift_left,lift_right]
  by_cases h : i.1 = ((tileGrid n m).symm j.1).1
  · simp [average,h,mul_comm]
  simp [average,h]

theorem spin_sandwich (U : Config (n*m)) (w : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    average n m U w * liftSpin (n:=n*m) A * (average n m U w).transpose =
      (((m:ℝ)^4*w^2:ℝ):ℂ) • liftSpin (n:=n) A := by
  have h := average_gram U w
  unfold scaledRows at h
  rw [←spin_transport,Matrix.mul_assoc,←average_real,h,
    Matrix.mul_smul,Matrix.mul_one]

def weight (m : ℕ) : ℝ := ((m:ℝ)^2 * Real.sqrt m)⁻¹

theorem weight_sq (m : ℕ) [NeZero m] : (m:ℝ)^4 * weight m ^ 2 = (m:ℝ)⁻¹ := by
  rw [weight,inv_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have p : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp
  left; ring

def stepRows (n m : ℕ) [NeZero n] [NeZero m] (U : Config (n*m)) := average n m U (weight m)

theorem step_gram (U : Config (n*m)) : scaledRows (stepRows n m U) (m:ℝ)⁻¹ := by
  simpa only [weight_sq] using average_gram U (weight m)

theorem step_charge (U : Config (n*m)) :
    stepRows n m U * charge (n:=n*m) * (stepRows n m U).transpose = (((m:ℝ)⁻¹):ℂ) • charge (n:=n) := by
  simpa only [weight_sq,Complex.ofReal_inv,charge,stepRows] using spin_sandwich U (weight m) chargeSpin

theorem step_chir (U : Config (n*m)) :
    chir (n:=n) * stepRows n m U = stepRows n m U * chir (n:=n*m) := spin_transport U _ _

def contact (h : ℝ) := (1+h⁻¹)/2

theorem update_contact (m h : ℝ) :
    (1 - m⁻¹)/2 + m⁻¹ * contact h = contact (m*h) := by
  unfold contact
  rw [mul_inv]
  ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.lift_left
#print axioms XuGap.MagneticGrid.Centered.lift_right
#print axioms XuGap.MagneticGrid.Centered.spin_transport
#print axioms XuGap.MagneticGrid.Centered.spin_sandwich
#print axioms XuGap.MagneticGrid.Centered.weight_sq
#print axioms XuGap.MagneticGrid.Centered.step_gram
#print axioms XuGap.MagneticGrid.Centered.step_charge
#print axioms XuGap.MagneticGrid.Centered.step_chir
#print axioms XuGap.MagneticGrid.Centered.update_contact

/-!
# The full fermion update at a fixed draw of the physical links
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot linkMeasure)
open Filter Topology MeasureTheory
variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

structure Layer (n m : ℕ) where
  S : Config n → Matrix (Slot m) (Slot n) ℂ
  r : ℝ
  pos : 0 ≤ r
  le : r ≤ 1
  factor : ∀ U, dilation (S U) r
  cont : ∀ i j, Continuous fun U => S U i j

def Layer.cell (n m L : ℕ) [NeZero n] [NeZero m] [NeZero L] (side : n = m*L) :
    Layer n m := by
  subst n
  exact ⟨stepRows m L,(L:ℝ)⁻¹,by positivity,
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)),
    (fun U => scaled_dilation (step_gram U)),average_continuous _⟩

omit [NeZero n] [NeZero m] in
theorem Layer.cell_r (n m L : ℕ) [NeZero n] [NeZero m] [NeZero L] (side : n = m*L) :
    (Layer.cell n m L side).r = (L:ℝ)⁻¹ := by
  subst n
  rfl

variable (D : Layer n m)

def Layer.act (D : Layer n m) (U : Config n) : State n →ₗ[ℂ] State m :=
  block (physical n) (physical m) (physical_size m) (D.S U)

theorem Layer.contract (U : Config n) (v : State n) : ‖D.act U v‖ ≤ ‖v‖ :=
  dilation_norm _ _ (physical_size n) _ (D.factor U) D.le D.pos v

theorem Layer.vacuum (U : Config n) (v : State n) :
    ⟪plusKet m,D.act U v⟫_ℂ = ⟪plusKet n,v⟫_ℂ :=
  block_empty (physical n) (physical m) _ _ _

theorem Layer.all_rows (U : Config n) (l : List (Slot m)) (v : State n) :
    ⟪ket Y (plusKet m) l,D.act U v⟫_ℂ =
    ⟪ket (fun j => LinearMap.adjoint (row X (D.S U j))) (plusKet n) l,v⟫_ℂ := by
  have a (j : Slot m) : LinearMap.adjoint (row X (D.S U j)) = row Y (star (D.S U j)) := by
    apply LinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro w
    rw [LinearMap.adjoint_inner_left]
    exact ((physical n).row_adj (D.S U j) u w).symm
  simp_rw [a]
  exact (block_read (physical n) (physical m) (physical_size m) (D.S U)
    (ket (physical m).Y (physical m).Ω l) v).trans
    (congrArg (fun y => ⟪y,v⟫_ℂ) (pull_word (physical n) (physical m) _ (D.S U) l))

def degree (d : ℕ) (v : State n) := slice (physical n) (physical_size n) d v

theorem Layer.by_degree (U : Config n) (d : ℕ) (v : State n) :
    degree d (D.act U v) = D.act U (degree d v) ∧
    ‖D.act U (degree d v)‖ ≤ (Real.sqrt D.r)^d * ‖degree d v‖ := by
  have a := slice_block (physical n) (physical m) (physical_size n) (physical_size m) (D.S U) d v
  refine ⟨a,?_⟩
  rw [act,degree,←a]
  exact dilation_degree _ _ _ _ (D.factor U) D.pos _ _

theorem Layer.joint :
    Continuous (fun z : Config n × State n => D.act z.1 z.2) :=
  moving_block (physical n) (physical m) (physical_size n) (physical_size m)
    (S:=fun z : Config n × State n => D.S z.1)
    (fun i j => (D.cont i j).comp continuous_fst) continuous_snd

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Layer.cell_r
#print axioms XuGap.MagneticGrid.Centered.Layer.contract
#print axioms XuGap.MagneticGrid.Centered.Layer.vacuum
#print axioms XuGap.MagneticGrid.Centered.Layer.all_rows
#print axioms XuGap.MagneticGrid.Centered.Layer.by_degree
#print axioms XuGap.MagneticGrid.Centered.Layer.joint
