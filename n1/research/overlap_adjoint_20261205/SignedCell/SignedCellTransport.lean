import SignedCellSites
import XuGap.ActualStationaryDeckCharacterDefect948

/-!
# A single cover displacement at both endpoints
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

variable [NeZero m] [NeZero L]
variable {p : Off L I} {q : Off L J} {u : Off L K} {C D t : ℝ}

def weight (m : ℕ) [NeZero m] (a : ℝ) (p : Off L I) (q : Off L J)
    (x : Node m I) (y : Node m J) : ℝ := Real.exp (a * dist p q x y)

theorem weight_ge (ha : 0 ≤ a) (p : Off L I) (q : Off L J)
    (x : Node m I) (y : Node m J) : 1 ≤ weight m a p q x y :=
  Real.one_le_exp (mul_nonneg ha (dist_nonneg _ _ _ _))

theorem weight_mul (ha : 0 ≤ a) (p : Off L I) (q : Off L J) (u : Off L K)
    (x : Node m I) (y : Node m J) (z : Node m K) :
    weight m a p u x z ≤ weight m a p q x y * weight m a q u y z := by
  unfold weight
  rw [←Real.exp_add,←mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (dist_triangle p q u x y z) ha)

omit [NeZero m] in
theorem shift_iff (x y : Site m) (r : Index) :
    y = torusShift m x r ↔ x = torusShift m y (-r) := by
  constructor
  · intro h
    rw [h,torusShift_add,add_neg_cancel,torusShift_zero]
  · intro h
    rw [h,torusShift_add,neg_add_cancel,torusShift_zero]

def block (r : Index) (B : Site m → I → J → COp) : Matrix (Node m I) (Node m J) ℂ :=
  fun x y => if y.1 = torusShift m x.1 r then
    colorEntry (B x.1 x.2.1 y.2.1) x.2.2 y.2.2 else 0

omit [NeZero m] in
theorem block_sub (r : Index) (B E : Site m → I → J → COp) :
    block r B - block r E = block r (fun x i j => B x i j - E x i j) := by
  ext x y
  simp only [Matrix.sub_apply,block,colorEntry_sub]
  split <;> simp

theorem block_mul [Fintype J] (r s : Index) (B : Site m → I → J → COp)
    (E : Site m → J → K → COp) :
    block r B * block s E = block (r+s)
      (fun x i k => ∑ j, B x i j * E (torusShift m x r) j k) := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single (torusShift m x.1 r)]
  · simp only [Fintype.sum_prod_type, block, if_true, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, torusShift_add, colorEntry_sum, colorEntry_mul]
  · intro z _ hz
    simp [block,hz]
  · simp

omit [NeZero m] [NeZero L] in
theorem block_one [DecidableEq I] :
    block 0 (fun (_ : Site m) (i j : I) => if i = j then (1 : COp) else 0) = 1 := by
  ext ⟨x,i,k⟩ ⟨y,j,l⟩
  have z (k l : CIndex) : colorEntry (0:COp) k l = 0 := by simp [colorEntry]
  by_cases hx : y=x <;> by_cases hi : i=j <;>
    simp [block,torusShift_zero,Matrix.one_apply,hx,hi,Ne.symm,eq_comm,colorEntry_one,z]

theorem block_bound [Fintype I] [Fintype J] (ha : 0 ≤ a)
    (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (p : Off L I) (q : Off L J) (r : Index) (B : Site m → I → J → COp)
    (hc : 0 ≤ C) (hb : ∀ x i j, ‖B x i j‖ ≤ C) :
    Both (weight m a p q) (block r B) (t * Real.exp (a * reach L r) * C) := by
  let v := Real.exp (a * reach L r) * C
  have hv : 0 ≤ v := mul_nonneg (Real.exp_pos _).le hc
  have h (x : Site m) (i : I × CIndex) (j : J × CIndex) :
      weight m a p q (x,i) (torusShift m x r,j) *
        ‖colorEntry (B x i.1 j.1) i.2 j.2‖ ≤ v := by
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (dist_jump p q x i j r) ha)) ((colorEntry_norm _ _ _).trans (hb _ _ _))
      (norm_nonneg _) (Real.exp_pos _).le
  have c (x y : Site m) (i : I × CIndex) (j : J × CIndex) :
      weight m a p q (x,i) (y,j) * ‖block r B (x,i) (y,j)‖ ≤
        if y = torusShift m x r then v else 0 := by
    by_cases he : y = torusShift m x r
    · subst y
      simpa only [block, if_true] using h x i j
    · simp [block,he]
  rw [mul_assoc t]
  constructor
  · rintro ⟨x,i⟩
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ => c x y i j).trans ?_
    simpa only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true,Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,
      show Fintype.card CIndex = 12 by decide,Nat.cast_ofNat] using
      (mul_le_mul_of_nonneg_right hj hv)
  · rintro ⟨y,j⟩
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => c x y i j).trans ?_
    simp_rw [shift_iff _ y r]
    simpa only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true,Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,
      show Fintype.card CIndex = 12 by decide,Nat.cast_ofNat] using
      (mul_le_mul_of_nonneg_right hi hv)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.weight
#print axioms XuGap.MagneticGrid.SignedCell.weight_ge
#print axioms XuGap.MagneticGrid.SignedCell.weight_mul
#print axioms XuGap.MagneticGrid.SignedCell.shift_iff
#print axioms XuGap.MagneticGrid.SignedCell.block
#print axioms XuGap.MagneticGrid.SignedCell.block_sub
#print axioms XuGap.MagneticGrid.SignedCell.block_mul
#print axioms XuGap.MagneticGrid.SignedCell.block_one
#print axioms XuGap.MagneticGrid.SignedCell.block_bound

/-!
# Actual signed transport between fine cell slots
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open XuGap.ActualStationaryDeckCharacter948
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
open XuGap.ActualStationaryAPSpinCocycle948 (apSign windingSum)
open XuGap.ActualStationaryAPNativePath948 (apU)

structure Links (m L : ℕ) where
  A : Config (m*L)
  χ : Fin 4 → ℂ
  unit : ∀ μ, ‖χ μ‖ = 1

def signs (ap : Fin 4 → Bool) (μ : Fin 4) : ℂ := if ap μ then -1 else 1

def signed (A : Config (m*L)) (ap : Fin 4 → Bool) : Links m L :=
  ⟨A, signs ap, by intro μ; unfold signs; split <;> simp⟩

variable [NeZero m] [NeZero L]

omit [NeZero m] [NeZero L] in
theorem signs_phase (ap : Fin 4 → Bool) (x : Site (m*L)) (r : Index) :
    phase (signs ap) x r = apSign ap x r := by
  unfold apSign windingSum phase
  rw [Finset.prod_congr (s₂ := Finset.univ)
    (g := fun μ => (-1:ℂ) ^ (if ap μ then ActualStationaryAPSpinCocycle948.wind x r μ else 0))
    rfl (by intro μ _; by_cases h : ap μ = true <;> simp [signs,h])]
  generalize (Finset.univ : Finset (Fin 4)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert μ s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]

theorem signed_links (A : Config (m*L)) (ap : Fin 4 → Bool) :
    charU (signs ap) (nativeU A) = apU ap (nativeU A) := by
  funext x μ
  rw [charU,apU,signs_phase (m:=m) (L:=L)]

def travel (V : Links m L) (p : Off L I) (q : Off L J)
    (x : Site m) (i : I) (j : J) (r : Index) : COp :=
  physicalOrderTransport (m*L) (charU V.χ (nativeU V.A)) (place p x i) (jump p q i j r)

variable (V : Links m L) (p : Off L I) (q : Off L J) (u : Off L K)

theorem travel_norm (x : Site m) (i : I) (j : J) (r : Index) :
    ‖travel V p q x i j r‖ ≤ 1 :=
  physicalOrderTransport_norm _ _ (charU_norm V.χ V.unit _ (native_norm V.A)) _ _

theorem travel_comm (x : Site m) (i : I) (j : J) (r : Index) (X : SOp) :
    Commute (travel V p q x i j r) (spinLift X) := by
  rw [travel,physicalOrderTransport_color]
  exact (spin_color_commute _ _).symm

theorem travel_self (x : Site m) (i : I) :
    travel V p p x i i 0 = 1 := by
  rw [travel, jump_self, physicalOrderTransport_zero]

theorem travel_star (x : Site m) (i : I) (j : J) (r : Index) :
    star (travel V p q x i j r) = travel V q p (torusShift m x r) j i (-r) := by
  have e : -jump p q i j r = jump q p j i (-r) := by
    funext μ
    simp only [Pi.neg_apply,jump]
    ring
  rw [travel, travel, physicalOrderTransport_star _ _
    (charU_star V.χ V.unit _ (native_star V.A)),jump_end,e]

theorem travel_defect (hd : 0 ≤ δ) (h : loops V.A δ)
    (x : Site m) (i : I) (j : J) (k : K) (r s : Index) :
    ‖travel V p q x i j r * travel V q u (torusShift m x r) j k s -
      travel V p u x i k (r+s)‖ ≤ 2*δ*(reach L r + reach L s)^2 := by
  unfold travel
  rw [← jump_end p q i j x r, ← jump_add p q u i j k,
    char_concat_norm V.χ V.unit]
  refine (native_concat hd h _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (length_nonneg _) (length_nonneg _))
      (add_le_add (jump_length p q i j r) (jump_length q u j k s)) 2) (by positivity)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Links
#print axioms XuGap.MagneticGrid.SignedCell.signs
#print axioms XuGap.MagneticGrid.SignedCell.signed
#print axioms XuGap.MagneticGrid.SignedCell.signs_phase
#print axioms XuGap.MagneticGrid.SignedCell.signed_links
#print axioms XuGap.MagneticGrid.SignedCell.travel
#print axioms XuGap.MagneticGrid.SignedCell.travel_norm
#print axioms XuGap.MagneticGrid.SignedCell.travel_comm
#print axioms XuGap.MagneticGrid.SignedCell.travel_self
#print axioms XuGap.MagneticGrid.SignedCell.travel_star
#print axioms XuGap.MagneticGrid.SignedCell.travel_defect

/-!
# Linear transport of one rectangular coefficient
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open scoped InnerProductSpace
variable [NeZero m] [NeZero L]
variable (V : Links m L) (p : Off L I) (q : Off L J) (u : Off L K)

def carried (r : Index) (X : Matrix I J SOp)
    (x : Site m) (i : I) (j : J) : COp :=
  spinLift (X i j) * travel V p q x i j r

def atom (r : Index) (X : Matrix I J SOp) : Matrix (Node m I) (Node m J) ℂ :=
  block r (carried V p q r X)

theorem atom_zero (r : Index) : atom V p q r 0 = 0 := by
  ext x y
  simp [atom,block,carried,spinLift_zero,colorEntry]

theorem atom_add (r : Index) (X Y : Matrix I J SOp) :
    atom V p q r (X+Y) = atom V p q r X + atom V p q r Y := by
  ext x y
  simp only [atom,block,carried,Matrix.add_apply,spinLift_add,add_mul,colorEntry_add]
  split <;> simp

theorem atom_smul (r : Index) (c : ℂ) (X : Matrix I J SOp) :
    atom V p q r (c • X) = c • atom V p q r X := by
  ext x y
  simp only [atom,block,carried,Matrix.smul_apply,spinLift_smul,smul_mul_assoc]
  split <;> simp [colorEntry,inner_smul_right]

theorem atom_unit [DecidableEq I] : atom V p p 0 1 = 1 := by
  have h (x : Site m) (i j : I) : carried V p p 0 1 x i j =
      if i=j then (1:COp) else 0 := by
    by_cases hi : i=j
    · subst j
      simp [carried,Matrix.one_apply,spinLift_one,travel_self]
    · simp [carried,Matrix.one_apply,spinLift_zero,hi]
  rw [atom,show carried V p p 0 1 = _ from funext fun x =>
    funext fun i => funext fun j => h x i j,block_one]

variable [Fintype I] [Fintype J] {t : ℝ}

theorem carried_norm (r : Index) (X : Matrix I J SOp) (x : Site m) (i : I) (j : J) :
    ‖carried V p q r X x i j‖ ≤ ‖X‖ := by
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (travel_norm V p q x i j r)).trans
    ((spinLift_norm _).trans (Matrix.norm_entry_le_entrywise_sup_norm X))

theorem atom_norm (r : Index) (X : Matrix I J SOp) : ‖atom V p q r X‖ ≤ ‖X‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg X)).mpr
  intro x y
  simp only [atom,block]
  split
  · exact (colorEntry_norm _ _ _).trans (carried_norm V p q r X _ _ _)
  · rw [norm_zero]; exact norm_nonneg _

def liftAt (r : Index) :
    Matrix I J SOp →L[ℂ] Matrix (Node m I) (Node m J) ℂ :=
  ({ toFun := atom V p q r
     map_add' := atom_add V p q r
     map_smul' := atom_smul V p q r } :
    Matrix I J SOp →ₗ[ℂ] Matrix (Node m I) (Node m J) ℂ).mkContinuous 1
      (fun X => (atom_norm V p q r X).trans_eq (one_mul _).symm)

theorem atom_bound (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (r : Index) (X : Matrix I J SOp) :
    Both (weight m a p q) (atom V p q r X) (price L a t r X) := by
  have e := block_bound ha hi hj p q r _ (norm_nonneg X) (carried_norm V p q r X)
  have hr := reach_nonneg L r
  exact e.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith : a*reach L r ≤ 2*a*reach L r)) ht) (norm_nonneg _))

def lift (F : Index → Matrix I J SOp) : Matrix (Node m I) (Node m J) ℂ :=
  ∑' r, atom V p q r (F r)

theorem lift_bound {F : Index → Matrix I J SOp} {C : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (h : Paid L a t F C) :
    Summable (fun r => atom V p q r (F r)) ∧ Both (weight m a p q) (lift V p q F) C := by
  obtain ⟨hs,he⟩ := Both.series (weight_ge ha p q)
    (fun r => price_nonneg _ _ ht _ _) h.1 (fun r => atom_bound V p q ha ht hi hj r (F r))
  exact ⟨hs,he.mono h.2⟩

omit [Fintype I] [Fintype J] in
theorem lift_unit [DecidableEq I] :
    lift V p p (fun r => if r=0 then 1 else 0) = 1 := by
  unfold lift
  rw [tsum_eq_single 0]
  · simp only [if_true,atom_unit]
  · intro r hr
    simp [hr,atom_zero]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.carried
#print axioms XuGap.MagneticGrid.SignedCell.atom
#print axioms XuGap.MagneticGrid.SignedCell.atom_zero
#print axioms XuGap.MagneticGrid.SignedCell.atom_add
#print axioms XuGap.MagneticGrid.SignedCell.atom_smul
#print axioms XuGap.MagneticGrid.SignedCell.atom_unit
#print axioms XuGap.MagneticGrid.SignedCell.carried_norm
#print axioms XuGap.MagneticGrid.SignedCell.atom_norm
#print axioms XuGap.MagneticGrid.SignedCell.liftAt
#print axioms XuGap.MagneticGrid.SignedCell.atom_bound
#print axioms XuGap.MagneticGrid.SignedCell.lift
#print axioms XuGap.MagneticGrid.SignedCell.lift_bound
#print axioms XuGap.MagneticGrid.SignedCell.lift_unit

/-!
# Mixed symbol error for one ordered pair of displacements
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

variable [NeZero m] [NeZero L]
variable (V : Links m L) (p : Off L I) (q : Off L J) (u : Off L K)
variable [Fintype J]

theorem carried_product (r s : Index) (X : Matrix I J SOp) (Y : Matrix J K SOp)
    (x : Site m) (i : I) (k : K) :
    (∑ j, carried V p q r X x i j * carried V q u s Y (torusShift m x r) j k) -
        carried V p u (r+s) (X*Y) x i k =
    ∑ j, spinLift (X i j * Y j k) * (travel V p q x i j r *
      travel V q u (torusShift m x r) j k s - travel V p u x i k (r+s)) := by
  have e (f : J → SOp) : spinLift (∑ j, f j) = ∑ j, spinLift (f j) :=
    map_sum spinLiftCLM f Finset.univ
  unfold carried
  rw [Matrix.mul_apply,e,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_sub,spinLift_mul]
  congr 1
  rw [mul_assoc, ←mul_assoc (travel V p q x i j r),
    (travel_comm V p q x i j r _).eq, mul_assoc, mul_assoc]

variable [Fintype I] [Fintype K]

theorem carried_defect (hd : 0 ≤ δ) (h : loops V.A δ)
    (r s : Index) (X : Matrix I J SOp) (Y : Matrix J K SOp)
    (x : Site m) (i : I) (k : K) :
    ‖(∑ j, carried V p q r X x i j * carried V q u s Y (torusShift m x r) j k) -
        carried V p u (r+s) (X*Y) x i k‖ ≤
    (Fintype.card J : ℝ) * (‖X‖ * ‖Y‖ * (2*δ*(reach L r+reach L s)^2)) := by
  rw [carried_product]
  refine (norm_sum_le _ _).trans ?_
  have e (j : J) : ‖spinLift (X i j * Y j k)‖ ≤ ‖X‖*‖Y‖ :=
    (spinLift_norm _).trans ((norm_mul_le _ _).trans
      (mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm X)
        (Matrix.norm_entry_le_entrywise_sup_norm Y) (norm_nonneg _) (norm_nonneg _)))
  refine (Finset.sum_le_sum fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul (e j) (travel_defect V p q u hd h x i j k r s)
      (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem atom_defect {t : ℝ} (ha : 0 < a) (hd : 0 ≤ δ) (h : loops V.A δ)
    (ht : 0 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t)
    (hj : (Fintype.card J : ℝ) ≤ t) (hk : (Fintype.card K : ℝ)*12 ≤ t)
    (r s : Index) (X : Matrix I J SOp) (Y : Matrix J K SOp) :
    Both (weight m a p u) (atom V p q r X * atom V q u s Y - atom V p u (r+s) (X*Y))
      ((8*δ/a^2) * (price L a t r X * price L a t s Y)) := by
  unfold atom
  rw [block_mul,block_sub]
  refine (block_bound ha.le hi hk p u (r+s) _ (by positivity)
    (carried_defect V p q u hd h r s X Y)).mono ?_
  have he : Real.exp (a * reach L (r+s)) ≤ Real.exp (a * (reach L r + reach L s)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (reach_add _ _ _) ha.le)
  have h1 := (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
    (pay_square (add_nonneg (reach_nonneg L r) (reach_nonneg L s)) ha)
  rw [mul_add (2*a),Real.exp_add] at h1
  unfold price
  calc
    _ = t * (‖X‖*‖Y‖*(2*δ)) * ((Fintype.card J : ℝ) *
          (Real.exp (a*reach L (r+s)) * (reach L r + reach L s)^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul hj h1
      (by positivity) ht) (by positivity : 0 ≤ t * (‖X‖*‖Y‖*(2*δ)))).trans_eq (by ring)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.carried_product
#print axioms XuGap.MagneticGrid.SignedCell.carried_defect
#print axioms XuGap.MagneticGrid.SignedCell.atom_defect
