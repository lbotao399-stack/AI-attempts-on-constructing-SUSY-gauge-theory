import NativeSign
import XuGap.ActualStationaryCurvedQ0Source948
import XuGap.ActualStationaryFreeGramEnvelope948

/-!
# Fine endpoints of a rectangular cell coefficient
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

abbrev Off (L : ℕ) (I : Type) := I → Fin 4 → Fin L
abbrev Node (m : ℕ) (I : Type) := Site m × I × CIndex

def root (m L : ℕ) : ZMod m →+ ZMod (m*L) :=
  ZMod.lift m ⟨⟨⟨fun z : ℤ => (z : ZMod (m*L)) * L, by simp⟩,
    fun u v => by simp [add_mul]⟩, by
      change ((m : ℤ) : ZMod (m*L)) * L = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]⟩

theorem root_cast (m L : ℕ) (z : ℤ) :
    root m L (z : ZMod m) = (z : ZMod (m*L)) * L := by
  unfold root
  rw [ZMod.lift_coe]
  rfl

def place (p : Off L I) (x : Site m) (i : I) : Site (m*L) :=
  fun μ => root m L (x μ) + (p i μ).val

def jump (p : Off L I) (q : Off L J) (i : I) (j : J) (r : Index) : Index :=
  fun μ => r μ * L + (q j μ).val - (p i μ).val

theorem jump_end (p : Off L I) (q : Off L J) (i : I) (j : J) (x : Site m) (r : Index) :
    torusShift (m*L) (place p x i) (jump p q i j r) = place q (torusShift m x r) j := by
  funext μ
  simp [torusShift,place,jump,root_cast]
  ring

theorem jump_add (p : Off L I) (q : Off L J) (u : Off L K)
    (i : I) (j : J) (k : K) (r s : Index) :
    jump p q i j r + jump q u j k s = jump p u i k (r+s) := by
  funext μ
  simp only [jump, Pi.add_apply]
  ring

theorem jump_self (p : Off L I) (i : I) : jump p p i i 0 = 0 := by
  funext μ
  simp [jump]

def reach (L : ℕ) (r : Index) : ℝ := L*(4+indexLength r)

theorem length_nonneg (r : Index) : 0 ≤ indexLength r :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem reach_nonneg (L : ℕ) (r : Index) : 0 ≤ reach L r :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by norm_num) (length_nonneg _))

theorem reach_add (L : ℕ) (r s : Index) : reach L (r+s) ≤ reach L r + reach L s := by
  unfold reach
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [indexLength_add_le r s]) (Nat.cast_nonneg _)

theorem jump_length (p : Off L I) (q : Off L J) (i : I) (j : J) (r : Index) :
    indexLength (jump p q i j r) ≤ reach L r := by
  have h (μ : Fin 4) : |((jump p q i j r μ : ℤ) : ℝ)| ≤
      (L : ℝ) * (1 + |(r μ : ℝ)|) := by
    simp only [jump, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hp : ((p i μ).val : ℝ) ≤ L := by exact_mod_cast (p i μ).isLt.le
    have hq : ((q j μ).val : ℝ) ≤ L := by exact_mod_cast (q j μ).isLt.le
    have u : 0 ≤ ((p i μ).val : ℝ) := Nat.cast_nonneg _
    have v : 0 ≤ ((q j μ).val : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (r μ : ℝ)) (Nat.cast_nonneg L : (0:ℝ)≤L)]
    · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (r μ : ℝ)) (Nat.cast_nonneg L : (0:ℝ)≤L)]
  refine (Finset.sum_le_sum fun μ _ => h μ).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp [reach,indexLength]

def dist [NeZero m] [NeZero L] (p : Off L I) (q : Off L J)
    (x : Node m I) (y : Node m J) : ℝ :=
  torusNatDist (m*L) (place p x.1 x.2.1) (place q y.1 y.2.1)

variable [NeZero m] [NeZero L] {p : Off L I} {q : Off L J} {u : Off L K}

theorem dist_nonneg (p : Off L I) (q : Off L J) (x : Node m I) (y : Node m J) :
    0 ≤ dist p q x y := Nat.cast_nonneg _

theorem dist_diag (p : Off L I) (x : Node m I) : dist p p x x = 0 := by
  let y := place p x.1 x.2.1
  have h := torusNatDist_le (m*L) y y 0 (torusShift_zero _ _)
  have h0 : indexNatLength 0 = 0 := by simp [indexNatLength]
  rw [h0] at h
  change (torusNatDist (m*L) y y : ℝ) = 0
  exact_mod_cast (Nat.eq_zero_of_le_zero h)

theorem dist_triangle (p : Off L I) (q : Off L J) (u : Off L K)
    (x : Node m I) (y : Node m J) (z : Node m K) :
    dist p u x z ≤ dist p q x y + dist q u y z := by
  unfold dist
  exact_mod_cast torusNatDist_triangle (m*L) (place p x.1 x.2.1)
    (place q y.1 y.2.1) (place u z.1 z.2.1)

theorem dist_jump (p : Off L I) (q : Off L J) (x : Site m)
    (i : I × CIndex) (j : J × CIndex) (r : Index) :
    dist p q (x,i) (torusShift m x r,j) ≤ reach L r := by
  refine le_trans ?_ (jump_length p q i.1 j.1 r)
  rw [← indexNatLength_cast]
  unfold dist
  exact_mod_cast torusNatDist_le (m*L) (place p x i.1)
    (place q (torusShift m x r) j.1) _ (jump_end p q i.1 j.1 x r)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Off
#print axioms XuGap.MagneticGrid.SignedCell.Node
#print axioms XuGap.MagneticGrid.SignedCell.root
#print axioms XuGap.MagneticGrid.SignedCell.root_cast
#print axioms XuGap.MagneticGrid.SignedCell.place
#print axioms XuGap.MagneticGrid.SignedCell.jump
#print axioms XuGap.MagneticGrid.SignedCell.jump_end
#print axioms XuGap.MagneticGrid.SignedCell.jump_add
#print axioms XuGap.MagneticGrid.SignedCell.jump_self
#print axioms XuGap.MagneticGrid.SignedCell.reach
#print axioms XuGap.MagneticGrid.SignedCell.length_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.reach_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.reach_add
#print axioms XuGap.MagneticGrid.SignedCell.jump_length
#print axioms XuGap.MagneticGrid.SignedCell.dist
#print axioms XuGap.MagneticGrid.SignedCell.dist_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.dist_diag
#print axioms XuGap.MagneticGrid.SignedCell.dist_triangle
#print axioms XuGap.MagneticGrid.SignedCell.dist_jump

/-!
# Rectangular weighted matrix estimates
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

variable [Fintype I] [Fintype J] [Fintype K] {C D : ℝ}

def Both (w : I → J → ℝ) (X : Matrix I J ℂ) (C : ℝ) : Prop :=
  (∀ i, ∑ j, w i j * ‖X i j‖ ≤ C) ∧ (∀ j, ∑ i, w i j * ‖X i j‖ ≤ C)

variable {w : I → J → ℝ} {X Y : Matrix I J ℂ}

theorem Both.mono (h : Both w X C) (he : C ≤ D) : Both w X D :=
  ⟨fun i => (h.1 i).trans he, fun j => (h.2 j).trans he⟩

theorem Both.add (h : Both w X C) (k : Both w Y D) (hw : ∀ i j, 0 ≤ w i j) :
    Both w (X+Y) (C+D) := by
  have e (i : I) (j : J) : w i j * ‖(X+Y) i j‖ ≤ w i j * ‖X i j‖ + w i j * ‖Y i j‖ := by
    rw [Matrix.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw _ _)
  constructor
  · intro i
    refine (Finset.sum_le_sum (fun j _ => e i j)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (h.1 i) (k.1 i)
  · intro j
    refine (Finset.sum_le_sum (fun i _ => e i j)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (h.2 j) (k.2 j)

theorem Both.neg (h : Both w X C) : Both w (-X) C := by
  simpa only [Both,Matrix.neg_apply,norm_neg] using h

theorem Both.norm_le (h : Both w X C) (hw : ∀ i j, 1 ≤ w i j) (hc : 0 ≤ C) : ‖X‖ ≤ C := by
  apply (Matrix.norm_le_iff hc).mpr
  intro i j
  calc
    _ ≤ w i j * ‖X i j‖ := le_mul_of_one_le_left (norm_nonneg _) (hw _ _)
    _ ≤ ∑ l, w i l * ‖X i l‖ := Finset.single_le_sum
      (fun l _ => mul_nonneg (zero_le_one.trans (hw i l)) (norm_nonneg (X i l))) (Finset.mem_univ j)
    _ ≤ _ := h.1 i

theorem Both.mul {v : J → K → ℝ} {z : I → K → ℝ} {Y : Matrix J K ℂ}
    (h : Both w X C) (k : Both v Y D) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hw : ∀ i j, 0 ≤ w i j) (hv : ∀ j l, 0 ≤ v j l) (hz : ∀ i l, 0 ≤ z i l)
    (ht : ∀ i j l, z i l ≤ w i j * v j l) :
    Both z (X*Y) (C*D) := by
  have e (i : I) (l : K) : z i l * ‖(X*Y) i l‖ ≤
      ∑ j, (w i j * ‖X i j‖) * (v j l * ‖Y j l‖) := by
    rw [Matrix.mul_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hz i l)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (ht i j l) (by positivity : 0 ≤ ‖X i j‖*‖Y j l‖)).trans_eq
      (by ring)
  constructor
  · intro i
    refine (Finset.sum_le_sum fun l _ => e i l).trans ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (k.1 j)
      (mul_nonneg (hw i j) (norm_nonneg _))).trans (by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (h.1 i) hd)
  · intro l
    refine (Finset.sum_le_sum fun i _ => e i l).trans ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h.2 j)
      (mul_nonneg (hv j l) (norm_nonneg _))).trans (by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (k.2 l) hc)

theorem Both.series {R : Type} {F : R → Matrix I J ℂ} {c : R → ℝ}
    (hw : ∀ i j, 1 ≤ w i j) (hc : ∀ r, 0 ≤ c r) (hs : Summable c)
    (he : ∀ r, Both w (F r) (c r)) :
    Summable F ∧ Both w (∑' r, F r) (∑' r, c r) := by
  classical
  have hf : Summable F := Summable.of_norm (Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun r => (he r).norm_le hw (hc r)) hs)
  have ht (s : Finset R) : Both w (∑ r ∈ s, F r) (∑ r ∈ s, c r) := by
    induction s using Finset.induction_on with
    | empty => simp [Both]
    | insert r s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h]
      exact (he r).add ih (fun _ _ => zero_le_one.trans (hw _ _))
  have hlim (i : I) (j : J) : Filter.Tendsto
      (fun s : Finset R => w i j * ‖(∑ r ∈ s, F r) i j‖) Filter.atTop
      (nhds (w i j * ‖(∑' r, F r) i j‖)) :=
    ((continuous_const.mul ((continuous_id.matrix_elem i j).norm)).tendsto _).comp hf.hasSum
  refine ⟨hf, ?_, ?_⟩
  · intro i
    exact le_of_tendsto_of_tendsto (tendsto_finset_sum _ fun j _ => hlim i j)
      hs.hasSum (Filter.Eventually.of_forall fun s => (ht s).1 i)
  · intro j
    exact le_of_tendsto_of_tendsto (tendsto_finset_sum _ fun i _ => hlim i j)
      hs.hasSum (Filter.Eventually.of_forall fun s => (ht s).2 j)

theorem Both.square {v : I → I → ℝ} {A : Matrix I I ℂ} (h : Both v A C) :
    bound v A C := h

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Both
#print axioms XuGap.MagneticGrid.SignedCell.Both.mono
#print axioms XuGap.MagneticGrid.SignedCell.Both.add
#print axioms XuGap.MagneticGrid.SignedCell.Both.neg
#print axioms XuGap.MagneticGrid.SignedCell.Both.norm_le
#print axioms XuGap.MagneticGrid.SignedCell.Both.mul
#print axioms XuGap.MagneticGrid.SignedCell.Both.series
#print axioms XuGap.MagneticGrid.SignedCell.Both.square

/-!
# Exponential cost on the integer cover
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

variable [Fintype I] [Fintype J] [Fintype K] {t C D : ℝ}

def price (L : ℕ) (a t : ℝ) (r : Index) (X : Matrix I J SOp) : ℝ :=
  t * Real.exp (2*a*reach L r) * ‖X‖

def Paid (L : ℕ) (a t : ℝ) (F : Index → Matrix I J SOp) (C : ℝ) : Prop :=
  Summable (fun r => price L a t r (F r)) ∧ (∑' r, price L a t r (F r)) ≤ C

theorem price_nonneg (L : ℕ) (a : ℝ) (ht : 0 ≤ t) (r : Index) (X : Matrix I J SOp) :
    0 ≤ price L a t r X := by unfold price; positivity

theorem price_ge (L : ℕ) (ha : 0 ≤ a) (ht : 1 ≤ t) (r : Index) (X : Matrix I J SOp) :
    ‖X‖ ≤ price L a t r X := by
  have hp := reach_nonneg L r
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le ht
    (Real.one_le_exp (by positivity)))

theorem Paid.mono {F : Index → Matrix I J SOp} (h : Paid L a t F C) (e : C ≤ D) :
    Paid L a t F D := ⟨h.1, h.2.trans e⟩

theorem Paid.nonneg {F : Index → Matrix I J SOp} (h : Paid L a t F C) (ht : 0 ≤ t) :
    0 ≤ C := (tsum_nonneg fun _ => price_nonneg _ _ ht _ _).trans h.2

theorem Paid.summable {F : Index → Matrix I J SOp} (h : Paid L a t F C)
    (ha : 0 ≤ a) (ht : 1 ≤ t) : Summable (fun r => ‖F r‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun r => price_ge L ha ht r (F r)) h.1

theorem entry_product {E : Type} [NormedRing E] (X : Matrix I J E) (Y : Matrix J K E) :
    ‖X*Y‖ ≤ Fintype.card J * ‖X‖ * ‖Y‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i k
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have e (j : J) : ‖X i j * Y j k‖ ≤ ‖X‖*‖Y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm X)
      (Matrix.norm_entry_le_entrywise_sup_norm Y) (norm_nonneg _) (norm_nonneg _))
  refine (Finset.sum_le_sum (fun j _ => e j)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem price_mul (L : ℕ) (ha : 0 ≤ a) (ht : 0 ≤ t) (hj : (Fintype.card J : ℝ) ≤ t)
    (r s : Index) (X : Matrix I J SOp) (Y : Matrix J K SOp) :
    price L a t (r+s) (X*Y) ≤ price L a t r X * price L a t s Y := by
  have he : Real.exp (2*a*reach L (r+s)) ≤
      Real.exp (2*a*reach L r) * Real.exp (2*a*reach L s) := by
    rw [←Real.exp_add, ←mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (reach_add L r s) (by positivity))
  have hm : ‖X*Y‖ ≤ t * ‖X‖ * ‖Y‖ :=
    (entry_product X Y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hj (norm_nonneg _)) (norm_nonneg _))
  unfold price
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he ht) hm (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem pay_square {d : ℝ} (hd : 0 ≤ d) (ha : 0 < a) :
    Real.exp (a*d) * d^2 ≤ 4/a^2 * Real.exp (2*a*d) := by
  have h : a*d/2 ≤ Real.exp (a*d/2) := by linarith [Real.add_one_le_exp (a*d/2)]
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [sq (Real.exp _), ←Real.exp_add, show a*d/2+a*d/2 = a*d by ring] at hsq
  rw [show 2*a*d=a*d+a*d by ring, Real.exp_add]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < a^2)]
  nlinarith [mul_le_mul_of_nonneg_left hsq (Real.exp_pos (a*d)).le]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.price
#print axioms XuGap.MagneticGrid.SignedCell.Paid
#print axioms XuGap.MagneticGrid.SignedCell.price_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.price_ge
#print axioms XuGap.MagneticGrid.SignedCell.Paid.mono
#print axioms XuGap.MagneticGrid.SignedCell.Paid.nonneg
#print axioms XuGap.MagneticGrid.SignedCell.Paid.summable
#print axioms XuGap.MagneticGrid.SignedCell.entry_product
#print axioms XuGap.MagneticGrid.SignedCell.price_mul
#print axioms XuGap.MagneticGrid.SignedCell.pay_square

/-!
# All fine sites and all their integer displacements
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

abbrev Digit (L : ℕ) := Fin 4 → Fin L

def digits (L : ℕ) : Off L (Digit L) := id

theorem digit_unique [NeZero L] {i j : Fin L} {r s : ℤ}
    (he : r*(L:ℤ) + i.val = s*(L:ℤ) + j.val) : i=j ∧ r=s := by
  have hL : (L:ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  have hm (v : ℤ) (u : Fin L) : (v*L+(u.val:ℤ)) % L = u.val := by
    rw [add_comm,mul_comm v,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.isLt)
  have hi : i=j := Fin.ext (by
    have h := congrArg (fun z : ℤ => z % (L:ℤ)) he
    change (r*L+(i.val:ℤ))%L = (s*L+(j.val:ℤ))%L at h
    rw [hm,hm] at h
    exact_mod_cast h)
  subst j
  exact ⟨rfl,mul_right_cancel₀ hL (add_right_cancel he)⟩

variable [NeZero L]

theorem jump_bijective (i : Digit L) :
    Function.Bijective (fun z : Digit L × Index => jump (digits L) (digits L) i z.1 z.2) := by
  constructor
  · rintro ⟨j,r⟩ ⟨k,s⟩ h
    have e (μ : Fin 4) : j μ = k μ ∧ r μ = s μ :=
      digit_unique (by
        have hu := congrArg (fun z : ℤ => z + (i μ).val) (congrFun h μ)
        simpa only [jump,digits,id_eq,sub_add_cancel] using hu)
    exact Prod.ext (funext fun μ => (e μ).1) (funext fun μ => (e μ).2)
  · intro z
    have hL : (0:ℤ) < L := by exact_mod_cast (NeZero.pos L)
    let v := fun μ => z μ + ((i μ).val:ℤ)
    let j : Digit L := fun μ => ⟨(v μ % L).toNat,by
      have hp := Int.emod_nonneg (v μ) hL.ne'
      have hl := Int.emod_lt_of_pos (v μ) hL
      omega⟩
    refine ⟨(j,fun μ => v μ / L),?_⟩
    funext μ
    change v μ / L * L + ((v μ % L).toNat:ℤ) - (i μ).val = z μ
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hL.ne'),mul_comm,add_comm,
      Int.emod_add_ediv,show v μ=z μ+(i μ).val from rfl,add_sub_cancel_right]

def displacements (i : Digit L) : (Digit L × Index) ≃ Index :=
  Equiv.ofBijective _ (jump_bijective i)

variable [NeZero m]

omit [NeZero L] in
theorem place_val (x : Site m) (i : Digit L) (μ : Fin 4) :
    (place (digits L) x i μ).val = (x μ).val * L + (i μ).val := by
  have hr : root m L (x μ) = ((x μ).val : ZMod (m*L)) * L := by
    simpa using root_cast m L ((x μ).val:ℤ)
  change (root m L (x μ) + ((i μ).val : ZMod (m*L))).val = _
  rw [hr,← Nat.cast_mul,← Nat.cast_add,ZMod.val_natCast_of_lt]
  have he := Nat.mul_le_mul_right L (ZMod.val_lt (x μ))
  rw [Nat.succ_mul] at he
  exact (Nat.add_lt_add_left (i μ).isLt _).trans_le he

theorem place_injective :
    Function.Injective (fun y : Site m × Digit L => place (digits L) y.1 y.2) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have he (μ : Fin 4) : i μ=j μ ∧ (x μ).val=(y μ).val := by
    have h' : (place (digits L) x i μ).val = (place (digits L) y j μ).val :=
      congrArg ZMod.val (congrFun h μ)
    rw [place_val,place_val] at h'
    have e := digit_unique (i:=i μ) (j:=j μ) (r:=(x μ).val) (s:=(y μ).val) (by exact_mod_cast h')
    exact ⟨e.1,by exact_mod_cast e.2⟩
  refine Prod.ext (funext fun μ => ?_) (funext fun μ => (he μ).1)
  exact (ZMod.natCast_zmod_val (x μ)).symm.trans
    ((congrArg (fun n : ℕ => (n : ZMod m)) (he μ).2).trans (ZMod.natCast_zmod_val _))

theorem place_bijective :
    Function.Bijective (fun y : Site m × Digit L => place (digits L) y.1 y.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨place_injective,?_⟩
  simp [Site,Digit,Fintype.card_fun,ZMod.card,mul_pow]

def regrid (m L : ℕ) [NeZero m] [NeZero L] :
    Node m (Digit L) ≃ (Site (m*L) × CIndex) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Equiv.ofBijective _ (place_bijective (m:=m) (L:=L))) (Equiv.refl _))

theorem regrid_apply (x : Node m (Digit L)) :
    regrid m L x = (place (digits L) x.1 x.2.1,x.2.2) := rfl

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Digit
#print axioms XuGap.MagneticGrid.SignedCell.digits
#print axioms XuGap.MagneticGrid.SignedCell.digit_unique
#print axioms XuGap.MagneticGrid.SignedCell.jump_bijective
#print axioms XuGap.MagneticGrid.SignedCell.displacements
#print axioms XuGap.MagneticGrid.SignedCell.place_val
#print axioms XuGap.MagneticGrid.SignedCell.place_injective
#print axioms XuGap.MagneticGrid.SignedCell.place_bijective
#print axioms XuGap.MagneticGrid.SignedCell.regrid
#print axioms XuGap.MagneticGrid.SignedCell.regrid_apply
