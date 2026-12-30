import SignedCellSites
import XuGap.ActualStationaryCoverGenericGroup948
import SignedCellTransport

/-!
# Ordered convolution before periodization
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

open XuGap.ActualStationaryCoverGenericGroup948
variable [Fintype I] [Fintype J] [Fintype K] {C D t : ℝ}

def convolution (F : Index → Matrix I J SOp) (G : Index → Matrix J K SOp)
    (d : Index) : Matrix I K SOp :=
  ∑' r : Index, F r * G (d-r)

variable {F : Index → Matrix I J SOp} {G : Index → Matrix J K SOp}

theorem Paid.pair (h : Paid L a t F C) (k : Paid L a t G D) (ht : 0 ≤ t) :
    Summable (fun z : Index × Index =>
      price L a t z.1 (F z.1) * price L a t z.2 (G z.2)) ∧
    (∑' z : Index × Index, price L a t z.1 (F z.1) * price L a t z.2 (G z.2)) ≤ C * D := by
  obtain ⟨hs,he⟩ := positive_product_sum _ _ (fun r => price_nonneg L a ht r (F r))
    (fun s => price_nonneg L a ht s (G s)) h.1 k.1
  exact ⟨hs,he.le.trans (mul_le_mul h.2 k.2
    (tsum_nonneg fun s => price_nonneg _ _ ht s (G s)) (h.nonneg ht))⟩

theorem Paid.pair_product (h : Paid L a t F C) (k : Paid L a t G D) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hj : (Fintype.card J : ℝ) ≤ t) :
    Summable (fun z : Index × Index => price L a t (z.1+z.2) (F z.1 * G z.2)) ∧
    (∑' z : Index × Index, price L a t (z.1+z.2) (F z.1 * G z.2)) ≤ C*D := by
  obtain ⟨hs,he⟩ := h.pair k ht
  have e (z : Index × Index) := price_mul L ha ht hj z.1 z.2 (F z.1) (G z.2)
  have hs' := Summable.of_nonneg_of_le (fun _ => price_nonneg _ _ ht _ _) e hs
  exact ⟨hs',(hs'.tsum_le_tsum e hs).trans he⟩

theorem Paid.conv (h : Paid L a t F C) (k : Paid L a t G D) (ha : 0 ≤ a)
    (ht : 1 ≤ t) (hj : (Fintype.card J : ℝ) ≤ t) :
    Paid L a t (convolution F G) (C*D) := by
  let w (r : Index) := t * Real.exp (2*a*reach L r)
  have hw (r : Index) : 1 ≤ w r := by
    have hr := reach_nonneg L r
    exact one_le_mul_of_one_le_of_one_le ht (Real.one_le_exp (by positivity))
  obtain ⟨hs,he⟩ := h.pair_product k ha (zero_le_one.trans ht) hj
  obtain ⟨hu,hv⟩ := grouped_weight w hw (fun z : Index × Index => F z.1 * G z.2) hs
  exact ⟨hu,hv.trans he⟩

theorem Paid.absolute (h : Paid L a t F C) (k : Paid L a t G D) (ha : 0 ≤ a)
    (ht : 1 ≤ t) (hj : (Fintype.card J : ℝ) ≤ t) :
    Summable (fun z : Index × Index => F z.1 * G z.2) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z =>
    price_ge L ha ht (z.1+z.2) (F z.1 * G z.2))
    (h.pair_product k ha (zero_le_one.trans ht) hj).1

theorem regroup {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (P : Index × Index → E) (hp : Summable P) :
    (∑' z, P z) = ∑' d, ∑' r, P (r,d-r) := by
  have hg := (sumPair (L:=Index)).symm.summable_iff.mpr hp
  exact ((sumPair (L:=Index)).symm.tsum_eq P).symm.trans hg.tsum_prod

theorem fiber_sum {E : Type} [NormedAddCommGroup E] [CompleteSpace E] {P : Index × Index → E}
    (hp : Summable P) (d : Index) : Summable (fun r : Index => P (r,d-r)) :=
  hp.comp_injective (fun _ _ e => (Prod.ext_iff.mp e).1)

omit [Fintype I] [Fintype K] in
theorem rectangular_tsum {E : Type} [NormedRing E] [NormedAlgebra ℂ E]
    {R S : Type} {B : R → Matrix I J E} {T : S → Matrix J K E}
    (h : Summable B) (k : Summable T)
    (hs : Summable (fun z : R × S => B z.1 * T z.2)) :
    (∑' r, B r) * (∑' s, T s) = ∑' z : R × S, B z.1 * T z.2 := by
  have left : HasSum (fun r => B r * ∑' s, T s) ((∑' r, B r) * (∑' s, T s)) :=
    h.hasSum.map (mulRightLinearMap I ℂ (∑' s, T s))
      (continuous_id.matrix_mul continuous_const)
  have right (r : R) : HasSum (fun s => B r * T s) (B r * ∑' s, T s) :=
    k.hasSum.map (mulLeftLinearMap K ℂ (B r))
      (continuous_const.matrix_mul continuous_id)
  exact left.unique (HasSum.prod_fiberwise hs.hasSum right)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.convolution
#print axioms XuGap.MagneticGrid.SignedCell.Paid.pair
#print axioms XuGap.MagneticGrid.SignedCell.Paid.pair_product
#print axioms XuGap.MagneticGrid.SignedCell.Paid.conv
#print axioms XuGap.MagneticGrid.SignedCell.Paid.absolute
#print axioms XuGap.MagneticGrid.SignedCell.regroup
#print axioms XuGap.MagneticGrid.SignedCell.fiber_sum
#print axioms XuGap.MagneticGrid.SignedCell.rectangular_tsum

/-!
# Covariantization of two distinct rectangular symbols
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

variable [NeZero m] [NeZero L] [Fintype I] [Fintype J] [Fintype K]
variable (V : Links m L) (p : Off L I) (q : Off L J) (u : Off L K)
variable {C D t : ℝ} {F : Index → Matrix I J SOp} {G : Index → Matrix J K SOp}

theorem direct_sum (ha : 0 ≤ a) (ht : 1 ≤ t)
    (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ) ≤ t)
    (hk : (Fintype.card K : ℝ)*12 ≤ t)
    (h : Paid L a t F C) (k : Paid L a t G D) :
    HasSum (fun z : Index × Index => atom V p u (z.1+z.2) (F z.1 * G z.2))
      (lift V p u (convolution F G)) := by
  have ht' := zero_le_one.trans ht
  have hs := (h.pair_product k ha ht' hj).1
  have hS := (Both.series (weight_ge ha p u) (fun z => price_nonneg _ _ ht' _ _)
    hs (fun z => atom_bound V p u ha ht' hi hk (z.1+z.2) (F z.1 * G z.2))).1
  have hpair := h.absolute k ha ht hj
  refine hS.hasSum_iff.mpr ?_
  rw [regroup _ hS]
  apply tsum_congr
  intro d
  simp only [add_sub_cancel]
  exact ((liftAt V p u d).hasSum (fiber_sum hpair d).hasSum).tsum_eq

theorem mixed_product (ha : 0 < a) (hd : 0 ≤ δ) (hc : loops V.A δ)
    (ht : 1 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t)
    (hj : (Fintype.card J : ℝ)*12 ≤ t) (hk : (Fintype.card K : ℝ)*12 ≤ t)
    (h : Paid L a t F C) (k : Paid L a t G D) :
    Both (weight m a p u) (lift V p q F * lift V q u G - lift V p u (convolution F G))
      ((8*δ/a^2) * (C*D)) := by
  have ht' := zero_le_one.trans ht
  have hj' : (Fintype.card J : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]
  have hF := (lift_bound V p q ha.le ht' hi hj h).1
  have hG := (lift_bound V q u ha.le ht' hj hk k).1
  have direct := direct_sum V p u ha.le ht hi hj' hk h k
  let two (z : Index × Index) := atom V p q z.1 (F z.1) * atom V q u z.2 (G z.2)
  let one (z : Index × Index) := atom V p u (z.1+z.2) (F z.1 * G z.2)
  let c (z : Index × Index) := price L a t z.1 (F z.1) * price L a t z.2 (G z.2)
  have hk0 : 0 ≤ 8*δ/a^2 := by positivity
  have hp (z : Index × Index) : 0 ≤ 8*δ/a^2 * c z := mul_nonneg hk0
    (mul_nonneg (price_nonneg _ _ ht' _ _) (price_nonneg _ _ ht' _ _))
  have hΔ (z : Index × Index) : Both (weight m a p u) (two z-one z) (8*δ/a^2*c z) :=
    atom_defect V p q u ha hd hc ht' hi hj' hk z.1 z.2 (F z.1) (G z.2)
  obtain ⟨hs,he⟩ := h.pair k ht'
  obtain ⟨hsub,hbound⟩ := Both.series (weight_ge ha.le p u) hp (hs.mul_left _) hΔ
  have htwo : Summable two := by
    have hx : Summable (fun z => two z - one z + one z) := hsub.add direct.summable
    simpa only [sub_add_cancel] using hx
  have eq : lift V p q F * lift V q u G - lift V p u (convolution F G) =
      ∑' z, (two z - one z) := by
    rw [htwo.tsum_sub (show Summable one from direct.summable),
      show (∑' z, one z) = _ from direct.tsum_eq]
    exact congrArg (fun M => M - lift V p u (convolution F G)) (rectangular_tsum hF hG htwo)
  rw [eq]
  refine hbound.mono ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left he hk0

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.direct_sum
#print axioms XuGap.MagneticGrid.SignedCell.mixed_product

/-!
# The four-dimensional cover at the curved Gram rate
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

open XuGap.ActualStationaryFreeGramEnvelope948
open XuGap.ActualMagneticStripMoments (length)
open XuGap.ActualNativeHaarWeights (indexLength_equiv)

theorem geometric (x : ℝ) (z : Cover) :
    env4 (Real.exp x) z = Real.exp (x * length z) := by
  unfold env4 env length
  simp only [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem index_sum (b L : ℝ) (hb : 0 < b) (hl : 1 ≤ L) :
    Summable (fun r : Index => Real.exp (-(b/L^2)*indexLength r)) ∧
    (∑' r : Index, Real.exp (-(b/L^2)*indexLength r)) ≤ (2*(1+b)/b)^4*L^8 := by
  obtain ⟨hs,he⟩ := actual_cover_bound b L hb hl
  have e : (fun r : Index => Real.exp (-(b/L^2)*indexLength r)) =
      fun r => env4 (Real.exp (-(b/L^2))) (displacementEquiv r) := by
    ext r
    rw [geometric,indexLength_equiv]
  rw [e]
  refine ⟨displacementEquiv.summable_iff.mpr hs, ?_⟩
  exact (displacementEquiv.tsum_eq _).le.trans he

def rate (L : ℕ) (b : ℝ) := b / (L : ℝ)^3

def coverCost (b T : ℝ) := T * Real.exp (8*b) * (2*(1+b)/b)^4

def Decay [Fintype I] [Fintype J] (L : ℕ) (b : ℝ) (F : Index → Matrix I J SOp) (D : ℝ) :=
  ∀ r, ‖F r‖ ≤ D * Real.exp (-(3*b/(L:ℝ)^2)*indexLength r)

theorem width [NeZero L] : 1 ≤ (L : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)

theorem rate_pos [NeZero L] (hb : 0 < b) : 0 < rate L b := by
  have hl := width (L:=L)
  unfold rate
  positivity

theorem coverCost_nonneg {T : ℝ} (ht : 0 ≤ T) (b : ℝ) :
    0 ≤ coverCost b T := by unfold coverCost; positivity

theorem rate_spend [NeZero L] (h : 0 ≤ b) (r : Index) :
    2 * rate L b * reach L r + (-(3*b/(L : ℝ)^2)*indexLength r) ≤
      8*b + (-(b/(L : ℝ)^2)*indexLength r) := by
  have hl := width (L:=L)
  have l2 : 1 ≤ (L : ℝ)^2 := one_le_pow₀ hl
  unfold rate reach
  have he : 2*(b/(L : ℝ)^3)*(L*(4+indexLength r)) + (-(3*b/(L:ℝ)^2)*indexLength r) =
      8*b/(L : ℝ)^2 + (-(b/(L:ℝ)^2)*indexLength r) := by field_simp; ring
  rw [he]
  exact add_le_add (div_le_self (by positivity) l2) le_rfl

theorem Decay.paid [NeZero L] [Fintype I] [Fintype J]
    {T t D : ℝ} {F : Index → Matrix I J SOp} (h : Decay L b F D)
    (hb : 0 < b) (hd : 0 ≤ D) (ht : 0 ≤ t) (ht' : t ≤ T*(L:ℝ)^4) :
    Paid L (rate L b) t F (coverCost b T * D * (L:ℝ)^12) := by
  obtain ⟨hs,he⟩ := index_sum b L hb width
  have ht0 := ht.trans ht'
  let c := T*(L:ℝ)^4 * Real.exp (8*b) * D
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg ht0 (Real.exp_pos _).le) hd
  have key (r : Index) : price L (rate L b) t r (F r) ≤
      c * Real.exp (-(b/(L:ℝ)^2)*indexLength r) := by
    have h1 := rate_spend (L:=L) hb.le r
    have he' := Real.exp_le_exp.mpr h1
    rw [Real.exp_add,Real.exp_add] at he'
    unfold price c
    calc
      _ ≤ T*(L:ℝ)^4 * Real.exp (2*rate L b*reach L r) *
          (D * Real.exp (-(3*b/(L:ℝ)^2)*indexLength r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht' (Real.exp_pos _).le)
          (h r) (norm_nonneg _) (mul_nonneg ht0 (Real.exp_pos _).le)
      _ = T*(L:ℝ)^4 * D * (Real.exp (2*rate L b*reach L r) *
          Real.exp (-(3*b/(L:ℝ)^2)*indexLength r)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left he' (mul_nonneg ht0 hd)).trans_eq (by ring)
  have hp := Summable.of_nonneg_of_le (fun r => price_nonneg _ _ ht _ _) key (hs.mul_left c)
  refine ⟨hp,(hp.tsum_le_tsum key (hs.mul_left c)).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left he hc).trans_eq (by unfold c coverCost; ring)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.geometric
#print axioms XuGap.MagneticGrid.SignedCell.index_sum
#print axioms XuGap.MagneticGrid.SignedCell.rate
#print axioms XuGap.MagneticGrid.SignedCell.coverCost
#print axioms XuGap.MagneticGrid.SignedCell.Decay
#print axioms XuGap.MagneticGrid.SignedCell.width
#print axioms XuGap.MagneticGrid.SignedCell.rate_pos
#print axioms XuGap.MagneticGrid.SignedCell.coverCost_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.rate_spend
#print axioms XuGap.MagneticGrid.SignedCell.Decay.paid

/-!
# The free coefficient in the spin basis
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

open UnitAddTorus
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualNativeBandHaar (basisSpin)
open XuGap.ActualNativeBandKernel (rankUnit rankUnit_norm rankUnit_basis)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)
open XuGap.ActualNativeHaarConvolution (Torus coeffCLM coeffCLM_apply coeff_mul)

abbrev Sym (I J : Type) := Matrix (I × Fin 4) (J × Fin 4) C(Torus,ℂ)

def spinBlock (A : Fin 4 → Fin 4 → ℂ) : SOp :=
  ∑ μ, ∑ ν, A μ ν • rankUnit μ ν

theorem spinBlock_entry (A : Fin 4 → Fin 4 → ℂ) (μ ν : Fin 4) :
    entryCLM μ ν (spinBlock A) = A μ ν := by
  have h (i j : Fin 4) : entryCLM μ ν (rankUnit i j) =
      if j=ν then (if i=μ then 1 else 0) else 0 := by
    rw [entryCLM_apply,rankUnit_basis]
    by_cases hj : j=ν <;> simp [hj,basisSpin,EuclideanSpace.single_apply,eq_comm]
  simp only [spinBlock,map_sum,map_smul,h, smul_eq_mul]
  simp [mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem spinBlock_norm (A : Fin 4 → Fin 4 → ℂ) {D : ℝ} (h : ∀ μ ν, ‖A μ ν‖ ≤ D) :
    ‖spinBlock A‖ ≤ 16*D := by
  have e (μ ν : Fin 4) : ‖A μ ν • rankUnit μ ν‖ ≤ D :=
    (norm_smul_le (A μ ν) (rankUnit μ ν)).trans ((mul_le_of_le_one_right (norm_nonneg (A μ ν))
      (rankUnit_norm μ ν)).trans (h μ ν))
  unfold spinBlock
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => e μ ν)).trans_eq ?_)
  simp [Finset.sum_const,nsmul_eq_mul]
  ring

def coeff (F : Sym I J) (r : Index) : Matrix I J SOp :=
  fun i j => spinBlock (fun μ ν => coeffCLM r (F (i,μ) (j,ν)))

theorem coeff_entry (F : Sym I J) (r : Index) (i : I) (j : J) (μ ν : Fin 4) :
    entryCLM μ ν (coeff F r i j) = mFourierCoeff (F (i,μ) (j,ν)) r :=
  spinBlock_entry _ _ _

theorem coeff_one [DecidableEq I] (r : Index) :
    coeff (1 : Sym I I) r = if r=0 then 1 else 0 := by
  ext i j : 1
  apply operator_ext
  intro μ ν
  have e (r : Index) : coeffCLM r 1 = if r=0 then 1 else 0 :=
    XuGap.ActualNativeHaarMatrix.coeff_one r
  change entryCLM μ ν (spinBlock _) = _
  rw [spinBlock_entry, Matrix.one_apply]
  by_cases hr : r=0 <;> by_cases hi : i=j <;> by_cases hμ : μ=ν <;>
    simp [hr,hi,hμ,e,entryCLM_apply,Matrix.one_apply,basisSpin,EuclideanSpace.single_apply,eq_comm]

theorem coeff_sub (F G : Sym I J) (r : Index) :
    coeff (F-G) r = coeff F r - coeff G r := by
  ext i j : 1
  apply operator_ext
  intro μ ν
  simp only [Matrix.sub_apply,map_sub,coeff_entry,←coeffCLM_apply]

theorem spin_product (X Y : SOp) (μ ν : Fin 4) :
    entryCLM μ ν (X*Y) = ∑ ρ, entryCLM μ ρ X * entryCLM ρ ν Y := by
  have e (v : Spin) : v = ∑ ρ, (v ρ) • basisSpin ρ := by
    apply PiLp.ext
    intro l
    change v l = (EuclideanSpace.proj l) (∑ ρ, (v ρ) • basisSpin ρ)
    rw [map_sum]
    simp [basisSpin,map_smul,EuclideanSpace.single_apply,Finset.sum_ite_eq,eq_comm]
  change X (Y (basisSpin ν)) μ = _
  nth_rw 1 [e (Y (basisSpin ν))]
  rw [map_sum]
  change (EuclideanSpace.proj μ) (∑ ρ, X ((Y (basisSpin ν) ρ) • basisSpin ρ)) = _
  simp only [map_sum,map_smul,entryCLM_apply]
  apply Finset.sum_congr rfl
  intro ρ _
  exact mul_comm _ _

def readEntry (i : I) (j : J) (μ ν : Fin 4) : Matrix I J SOp →+ ℂ where
  toFun X := entryCLM μ ν (X i j)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

theorem entry_continuous (i : I) (j : J) (μ ν : Fin 4) :
    Continuous (readEntry i j μ ν) :=
  (entryCLM μ ν).continuous.comp (continuous_id.matrix_elem i j)

theorem entry_mul [Fintype J] (F : Sym I J) (G : Sym J K) (r s : Index)
    (i : I) (k : K) (μ ν : Fin 4) :
    readEntry i k μ ν (coeff F r * coeff G s) =
      ∑ l : J × Fin 4, coeffCLM r (F (i,μ) l) * coeffCLM s (G l (k,ν)) := by
  change entryCLM μ ν ((coeff F r * coeff G s) i k) = _
  simp only [Matrix.mul_apply,map_sum,spin_product,coeff_entry,coeffCLM_apply,Fintype.sum_prod_type]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Sym
#print axioms XuGap.MagneticGrid.SignedCell.spinBlock
#print axioms XuGap.MagneticGrid.SignedCell.spinBlock_entry
#print axioms XuGap.MagneticGrid.SignedCell.spinBlock_norm
#print axioms XuGap.MagneticGrid.SignedCell.coeff
#print axioms XuGap.MagneticGrid.SignedCell.coeff_entry
#print axioms XuGap.MagneticGrid.SignedCell.coeff_one
#print axioms XuGap.MagneticGrid.SignedCell.coeff_sub
#print axioms XuGap.MagneticGrid.SignedCell.spin_product
#print axioms XuGap.MagneticGrid.SignedCell.readEntry
#print axioms XuGap.MagneticGrid.SignedCell.entry_continuous
#print axioms XuGap.MagneticGrid.SignedCell.entry_mul

/-!
# Exact convolution from genuine Haar coefficients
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

open UnitAddTorus
open XuGap.ActualNativeBandOperatorMoments (entryCLM operator_ext)
open XuGap.ActualNativeHaarConvolution (coeffCLM coeffCLM_apply coeff_mul)
variable [Fintype I] [Fintype J] [Fintype K]
variable {C D t : ℝ} {F : Sym I J} {G : Sym J K}

theorem Paid.haar (h : Paid L a t (coeff F) C) (ha : 0 ≤ a) (ht : 1 ≤ t)
    (i : I × Fin 4) (j : J × Fin 4) :
    Summable (fun r => ‖mFourierCoeff (F i j) r‖) := by
  have e (r : Index) : ‖mFourierCoeff (F i j) r‖ ≤
      ‖entryCLM i.2 j.2‖ * ‖coeff F r‖ := by
    rw [← coeff_entry F r i.1 j.1 i.2 j.2]
    exact ((entryCLM _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (Matrix.norm_entry_le_entrywise_sup_norm _) (norm_nonneg _))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) e
    ((h.summable ha ht).mul_left _)

omit [Fintype K] in
theorem entry_sum (h : Paid L a t (coeff F) C) (ha : 0 ≤ a) (ht : 1 ≤ t)
    (G : Sym J K) (r : Index) (i : I × Fin 4) (k : K × Fin 4) :
    HasSum (fun s : Index => ∑ j, coeffCLM s (F i j) * coeffCLM (r-s) (G j k))
      (coeffCLM r ((F*G) i k)) := by
  rw [Matrix.mul_apply,map_sum]
  exact hasSum_sum (s:=Finset.univ)
    (f:=fun j s => coeffCLM s (F i j) * coeffCLM (r-s) (G j k))
    (fun j _ => coeff_mul (F i j) (G j k) r (h.haar ha ht i j))

theorem coeff_product (h : Paid L a t (coeff F) C) (k : Paid L a t (coeff G) D)
    (ha : 0 ≤ a) (ht : 1 ≤ t) (hj : (Fintype.card J : ℝ) ≤ t) :
    convolution (coeff F) (coeff G) = coeff (F*G) := by
  funext d
  ext i l : 1
  apply operator_ext
  intro μ ν
  have hp := Paid.absolute (F:=coeff F) (G:=coeff G) h k ha ht hj
  have hi : Function.Injective (fun r : Index => (r,d-r)) :=
    fun _ _ he => (Prod.ext_iff.mp he).1
  have hsum := (hp.comp_injective hi).hasSum
  have e : HasSum (fun r => readEntry i l μ ν (coeff F r * coeff G (d-r)))
      (entryCLM μ ν (convolution (coeff F) (coeff G) d i l)) :=
    hsum.map (readEntry i l μ ν) (entry_continuous i l μ ν)
  simp_rw [entry_mul] at e
  rw [coeff_entry]
  exact e.unique (entry_sum h ha ht G d (i,μ) (l,ν))

theorem symbol_product (V : Links m L) [NeZero m] [NeZero L]
    (p : Off L I) (q : Off L J) (u : Off L K)
    (ha : 0 < a) (hd : 0 ≤ δ) (hc : loops V.A δ)
    (ht : 1 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t)
    (hj : (Fintype.card J : ℝ)*12 ≤ t) (hk : (Fintype.card K : ℝ)*12 ≤ t)
    (h : Paid L a t (coeff F) C) (k : Paid L a t (coeff G) D) :
    Both (weight m a p u) (lift V p q (coeff F) * lift V q u (coeff G) - lift V p u (coeff (F*G)))
      ((8*δ/a^2) * (C*D)) := by
  have hh : (Fintype.card J : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]
  rw [← coeff_product h k ha.le ht hh]
  exact mixed_product V p q u ha hd hc ht hi hj hk h k

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Paid.haar
#print axioms XuGap.MagneticGrid.SignedCell.entry_sum
#print axioms XuGap.MagneticGrid.SignedCell.coeff_product
#print axioms XuGap.MagneticGrid.SignedCell.symbol_product
