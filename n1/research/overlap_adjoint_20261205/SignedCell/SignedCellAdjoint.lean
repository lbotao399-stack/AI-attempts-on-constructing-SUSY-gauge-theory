import SignedCellProduct

/-!
# Reversing endpoints, paths and the free symbol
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

open XuGap.ActualNativeBandHaar (basisSpin)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)
open XuGap.ActualNativeHaarReality (coeff_conj)
open XuGap.ActualNativeQColorAdjoint (spinLift_star)

theorem entry_star (T : SOp) (μ ν : Fin 4) :
    entryCLM μ ν (star T) = star (entryCLM ν μ T) := by
  rw [entryCLM_apply,entryCLM_apply,ContinuousLinearMap.star_eq_adjoint]
  simpa [basisSpin,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using
    ContinuousLinearMap.adjoint_inner_right T (basisSpin μ) (basisSpin ν)

theorem coeff_star (F : Sym I J) (r : Index) : coeff Fᴴ r = (coeff F (-r))ᴴ := by
  ext j i : 1
  apply operator_ext
  intro μ ν
  rw [Matrix.conjTranspose_apply,entry_star,coeff_entry,coeff_entry]
  exact XuGap.ActualNativeHaarReality.coeff_conj (F (i,ν) (j,μ)) r

theorem reach_neg (L : ℕ) (r : Index) : reach L (-r) = reach L r := by
  simp [reach,indexLength]

theorem Paid.star [Fintype I] [Fintype J] {C t : ℝ} {F : Sym I J}
    (h : Paid L a t (coeff F) C) : Paid L a t (coeff Fᴴ) C := by
  letI : NormedStarGroup SOp := ⟨fun X => by
    rw [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]⟩
  have hs (X : Matrix I J SOp) : ‖Xᴴ‖ = ‖X‖ := Matrix.norm_conjTranspose X
  let f (r : Index) := price L a t r (coeff F r)
  have e : (fun r => price L a t r (coeff Fᴴ r)) = f ∘ (Equiv.neg Index) := by
    funext r
    simp only [Function.comp_apply,Equiv.neg_apply,f,price,coeff_star,hs,reach_neg]
  unfold Paid
  rw [e]
  exact ⟨(Equiv.neg Index).summable_iff.mpr h.1, ((Equiv.neg Index).tsum_eq f).le.trans h.2⟩

variable [NeZero m] [NeZero L]
variable (V : Links m L) (p : Off L I) (q : Off L J)

theorem atom_star (r : Index) (X : Matrix I J SOp) :
    (atom V p q r X)ᴴ = atom V q p (-r) Xᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  simp only [atom,block,carried,Matrix.conjTranspose_apply]
  simp only [shift_iff y.1 x.1 r]
  split
  · next h =>
      rw [← colorEntry_star,star_mul,spinLift_star,travel_star]
      have e : torusShift m y.1 r = x.1 := ((shift_iff y.1 x.1 r).mpr h).symm
      rw [e,(travel_comm V q p x.1 x.2.1 y.2.1 (-r) _).eq]
  · simp

theorem lift_star (F : Sym I J) :
    (lift V p q (coeff F))ᴴ = lift V q p (coeff Fᴴ) := by
  unfold lift
  rw [Matrix.conjTranspose_tsum, ← (Equiv.neg Index).tsum_eq
    (fun r => atom V q p r (coeff Fᴴ r))]
  apply tsum_congr
  intro r
  simp only [atom_star,Equiv.neg_apply,coeff_star,neg_neg]

theorem dist_symm (x : Node m I) (y : Node m J) : dist p q x y = dist q p y x := by
  have e (i j : Site (m*L)) : torusNatDist (m*L) j i ≤ torusNatDist (m*L) i j := by
    obtain ⟨r,he,hr⟩ := torusNatDist_spec (m*L) i j
    have hs := torusNatDist_le (m*L) j i (-r) ((shift_iff i j r).mp he.symm).symm
    rw [←hr]
    simpa [indexNatLength] using hs
  exact congrArg (fun n : ℕ => (n : ℝ)) (le_antisymm
    (e (place q y.1 y.2.1) (place p x.1 x.2.1))
    (e (place p x.1 x.2.1) (place q y.1 y.2.1)))

theorem Both.star [Fintype I] [Fintype J] {C : ℝ} {p : Off L I} {q : Off L J}
    {A : Matrix (Node m I) (Node m J) ℂ} (h : Both (weight m a p q) A C) :
    Both (weight m a q p) Aᴴ C := by
  have e (x : Node m J) (y : Node m I) : weight m a q p x y = weight m a p q y x :=
    congrArg (fun d => Real.exp (a*d)) (dist_symm q p x y)
  constructor
  · intro x
    simpa only [e,Matrix.conjTranspose_apply,norm_star] using h.2 x
  · intro y
    simpa only [e,Matrix.conjTranspose_apply,norm_star] using h.1 y

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.entry_star
#print axioms XuGap.MagneticGrid.SignedCell.coeff_star
#print axioms XuGap.MagneticGrid.SignedCell.reach_neg
#print axioms XuGap.MagneticGrid.SignedCell.Paid.star
#print axioms XuGap.MagneticGrid.SignedCell.atom_star
#print axioms XuGap.MagneticGrid.SignedCell.lift_star
#print axioms XuGap.MagneticGrid.SignedCell.dist_symm
#print axioms XuGap.MagneticGrid.SignedCell.Both.star

/-!
# Products of the actual perturbed rectangular rows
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
variable {V : Links m L} {p : Off L I} {q : Off L J} {u : Off L K}
variable {C D E B t : ℝ} {F : Sym I J} {G : Sym J K}
variable {X : Matrix (Node m I) (Node m J) ℂ} {Y : Matrix (Node m J) (Node m K) ℂ}

structure Matches (V : Links m L) (a t : ℝ) (p : Off L I) (q : Off L J)
    (X : Matrix (Node m I) (Node m J) ℂ) (F : Sym I J) (C E : ℝ) : Prop where
  paid : Paid L a t (coeff F) C
  error : Both (weight m a p q) (X - lift V p q (coeff F)) E

theorem Matches.star (h : Matches V a t p q X F C E) :
    Matches V a t q p Xᴴ Fᴴ C E := by
  have e := h.error.star
  rw [Matrix.conjTranspose_sub,lift_star] at e
  exact ⟨h.paid.star,e⟩

theorem Matches.mono (h : Matches V a t p q X F C E) (hc : C ≤ D) (he : E ≤ B) :
    Matches V a t p q X F D B :=
  ⟨h.paid.mono hc,h.error.mono he⟩

theorem Matches.actual (h : Matches V a t p q X F C E) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t) :
    Both (weight m a p q) X (C+E) := by
  have e := (lift_bound V p q ha ht hi hj h.paid).2
  have hg := e.add h.error (fun _ _ => (Real.exp_pos _).le)
  rwa [add_sub_cancel] at hg

theorem Both.compose (h : Both (weight m a p q) X C) (k : Both (weight m a q u) Y D)
    (ha : 0 ≤ a) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    Both (weight m a p u) (X*Y) (C*D) :=
  h.mul k hc hd (fun _ _ => (Real.exp_pos _).le) (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ => (Real.exp_pos _).le) (weight_mul ha p q u)

theorem Matches.product_error (h : Matches V a t p q X F C E)
    (k : Matches V a t q u Y G D B)
    (ha : 0 < a) (hd : 0 ≤ δ) (hc : loops V.A δ) (ht : 1 ≤ t)
    (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (hk : (Fintype.card K : ℝ)*12 ≤ t)
    (he : 0 ≤ E) (hb : 0 ≤ B) :
    Both (weight m a p u) (X*Y - lift V p u (coeff (F*G)))
      (E*(D+B) + C*B + 8*δ/a^2*(C*D)) := by
  have ht' := zero_le_one.trans ht
  have h1 := h.error.compose (k.actual ha.le ht' hj hk) ha.le he
    (add_nonneg (k.paid.nonneg ht') hb)
  have h2 := (lift_bound V p q ha.le ht' hi hj h.paid).2.compose k.error ha.le
    (h.paid.nonneg ht') hb
  have h3 := symbol_product V p q u ha hd hc ht hi hj hk h.paid k.paid
  have hw : ∀ i j, 0 ≤ weight m a p u i j := fun _ _ => (Real.exp_pos _).le
  have hu := (h1.add h2 hw).add h3 hw
  have e : (X - lift V p q (coeff F))*Y + lift V p q (coeff F)*(Y-lift V q u (coeff G)) +
      (lift V p q (coeff F) * lift V q u (coeff G) - lift V p u (coeff (F*G))) =
      X*Y - lift V p u (coeff (F*G)) := by
    rw [Matrix.sub_mul,Matrix.mul_sub]
    abel
  rwa [e] at hu

theorem Matches.product (h : Matches V a t p q X F C E)
    (k : Matches V a t q u Y G D B)
    (ha : 0 < a) (hd : 0 ≤ δ) (hc : loops V.A δ) (ht : 1 ≤ t)
    (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (hk : (Fintype.card K : ℝ)*12 ≤ t)
    (he : 0 ≤ E) (hb : 0 ≤ B) :
    Matches V a t p u (X*Y) (F*G) (C*D)
      (E*(D+B) + C*B + 8*δ/a^2*(C*D)) := by
  refine ⟨?_,h.product_error k ha hd hc ht hi hj hk he hb⟩
  have hj' : (Fintype.card J : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]
  rw [← coeff_product h.paid k.paid ha.le ht hj']
  exact h.paid.conv k.paid ha.le ht hj'

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Matches
#print axioms XuGap.MagneticGrid.SignedCell.Matches.star
#print axioms XuGap.MagneticGrid.SignedCell.Matches.mono
#print axioms XuGap.MagneticGrid.SignedCell.Matches.actual
#print axioms XuGap.MagneticGrid.SignedCell.Both.compose
#print axioms XuGap.MagneticGrid.SignedCell.Matches.product_error
#print axioms XuGap.MagneticGrid.SignedCell.Matches.product

/-!
# Paying for the two Gram multiplications at exponents thirty and forty-two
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

def productCost (b C E : ℝ) := E*(C+E) + C*E + (8/b^2)*(C*C)

variable {C E : ℝ} {d : ℕ}

theorem productCost_nonneg (b : ℝ) (hc : 0 ≤ C) (he : 0 ≤ E) :
    0 ≤ productCost b C E := by unfold productCost; positivity

theorem rate_identity (b δ : ℝ) (L : ℕ) :
    8*δ/(rate L b)^2 = (8/b^2)*δ*(L:ℝ)^6 := by
  unfold rate
  rw [div_pow,div_div_eq_mul_div]
  ring

theorem product_arithmetic {L : ℝ} (hl : 1 ≤ L) (hd : 6 ≤ d)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hδ : 0 ≤ δ) (hs : δ*L^d ≤ 1) (b : ℝ) :
    E*δ*L^(12+d) * (C*L^12 + E*δ*L^(12+d)) +
      C*L^12 * (E*δ*L^(12+d)) + (8/b^2)*δ*L^6 * (C*L^12 * (C*L^12)) ≤
      productCost b C E * δ * L^(24+d) := by
  have hp := zero_le_one.trans hl
  have he' : E*δ*L^(12+d) ≤ E*L^12 := by
    calc
      _ = E*L^12 * (δ*L^d) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hs
  have h1 := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (C*L^12)) he') (by positivity : 0 ≤ E*δ*L^(12+d))
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hd)
    (by positivity : 0 ≤ (8/b^2)*δ)
  refine (add_le_add (add_le_add h1 le_rfl)
    (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ C*L^12*(C*L^12)))).trans_eq ?_
  unfold productCost
  rw [pow_add,pow_add]
  ring

theorem small18 [NeZero L] (hδ : 0 ≤ δ) (hs : δ*(L:ℝ)^18 ≤ 1) :
    δ*(L:ℝ)^6 ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ width (by decide : 6≤18)) hδ).trans hs

variable [NeZero m] [NeZero L] [Fintype I] [Fintype J] [Fintype K]
variable {V : Links m L} {p : Off L I} {q : Off L J} {u : Off L K}
variable {t : ℝ} {F : Sym I J} {G : Sym J K}
variable {X : Matrix (Node m I) (Node m J) ℂ} {Y : Matrix (Node m J) (Node m K) ℂ}

theorem Matches.scale (h : Matches V (rate L b) t p q X F (C*(L:ℝ)^12) (E*δ*(L:ℝ)^(12+d)))
    (k : Matches V (rate L b) t q u Y G (C*(L:ℝ)^12) (E*δ*(L:ℝ)^(12+d)))
    (hb : 0 < b) (hc : 0 ≤ C) (he : 0 ≤ E) (hδ : 0 ≤ δ) (hv : loops V.A δ)
    (ht : 1 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t)
    (hj : (Fintype.card J : ℝ)*12 ≤ t) (hk : (Fintype.card K : ℝ)*12 ≤ t)
    (hd : 6 ≤ d) (hs : δ*(L:ℝ)^d ≤ 1) :
    Both (weight m (rate L b) p u) (X*Y-lift V p u (coeff (F*G)))
      (productCost b C E * δ * (L:ℝ)^(24+d)) := by
  have h' := h.product_error k (rate_pos hb) hδ hv ht hi hj hk (by positivity) (by positivity)
  rw [rate_identity] at h'
  exact h'.mono (product_arithmetic width hd hc he hδ hs b)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.productCost
#print axioms XuGap.MagneticGrid.SignedCell.productCost_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.rate_identity
#print axioms XuGap.MagneticGrid.SignedCell.product_arithmetic
#print axioms XuGap.MagneticGrid.SignedCell.small18
#print axioms XuGap.MagneticGrid.SignedCell.Matches.scale

/-!
# The identity, differences and inverse cancellation on the true torus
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

open Matrix
variable [NeZero m] [NeZero L] [Fintype I] [DecidableEq I]
variable {C D t : ℝ} {F G : Sym I I}
variable (V : Links m L) (p : Off L I)

omit [Fintype I] in
theorem lift_one : lift V p p (coeff 1) = 1 := by
  rw [show coeff (1 : Sym I I) = (fun r => if r=0 then 1 else 0)
      from funext coeff_one,lift_unit]

omit [Fintype I] in
theorem one_sum :
    HasSum (fun r => atom V p p r (coeff 1 r)) 1 := by
  have h : Summable (fun r => atom V p p r (coeff 1 r)) := by
    apply summable_of_ne_finset_zero (s:={0})
    intro r hr
    rw [coeff_one,if_neg (by simpa using hr),atom_zero]
  exact h.hasSum_iff.mpr (lift_one V p)

omit [DecidableEq I] in
theorem lift_sub (h : Summable (fun r => atom V p p r (coeff F r)))
    (k : Summable (fun r => atom V p p r (coeff G r))) :
    lift V p p (coeff (F-G)) = lift V p p (coeff F) - lift V p p (coeff G) := by
  unfold lift
  rw [← h.tsum_sub k]
  apply tsum_congr
  intro r
  rw [coeff_sub]
  exact map_sub (liftAt V p p r) _ _

theorem lift_complete (ha : 0 ≤ a) (ht : 0 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t)
    (h : Paid L a t (coeff F) C) (k : Paid L a t (coeff G) D) :
    lift V p p (coeff (F+1-G)) = lift V p p (coeff F) + 1 - lift V p p (coeff G) := by
  have hs := (lift_bound V p p ha ht hi hi h).1
  have ks := (lift_bound V p p ha ht hi hi k).1
  have e (r : Index) : coeff (F+1) r = coeff F r + coeff 1 r := by
    have eq := coeff_sub (F+1) (1:Sym I I) r
    rw [add_sub_cancel_right] at eq
    exact (eq_sub_iff_add_eq.mp eq).symm
  have hsum : HasSum (fun r => atom V p p r (coeff (F+1) r))
      (lift V p p (coeff F) + 1) := by
    simp_rw [e,atom_add]
    exact hs.hasSum.add (one_sum V p)
  rw [lift_sub V p hsum.summable ks,show lift V p p (coeff (F+1)) = _ from hsum.tsum_eq]

theorem inverse_error (ha : 0 < a) (hd : 0 ≤ δ) (hc : loops V.A δ)
    (ht : 1 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t)
    (h : Paid L a t (coeff F) C) (k : Paid L a t (coeff G) D)
    (e : F*G = 1) :
    Both (weight m a p p) (1 - lift V p p (coeff F) * lift V p p (coeff G))
      ((8*δ/a^2) * (C*D)) := by
  have h' := (symbol_product V p p p ha hd hc ht hi hi hi h k).neg
  rwa [e,lift_one,neg_sub] at h'

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.lift_one
#print axioms XuGap.MagneticGrid.SignedCell.one_sum
#print axioms XuGap.MagneticGrid.SignedCell.lift_sub
#print axioms XuGap.MagneticGrid.SignedCell.lift_complete
#print axioms XuGap.MagneticGrid.SignedCell.inverse_error

/-!
# The target Gram and the completed source Gram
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

open Matrix

def gramCost (b C E : ℝ) := productCost b C (productCost b C E)+E

theorem gramCost_nonneg {C E : ℝ} (b : ℝ) (hc : 0 ≤ C) (he : 0 ≤ E) :
    0 ≤ gramCost b C E :=
  add_nonneg (productCost_nonneg _ hc (productCost_nonneg _ hc he)) he

variable [NeZero m] [NeZero L] [Fintype I] [Fintype J] [DecidableEq J]
variable {V : Links m L} {p : Off L I} {q : Off L J}
variable {t C E : ℝ} {F : Sym I J} {G : Sym J J}
variable {X : Matrix (Node m I) (Node m J) ℂ} {P : Matrix (Node m J) (Node m J) ℂ}

omit [DecidableEq J] in
theorem occupied_row
    (h : Matches V (rate L b) t p q X F (C*(L:ℝ)^12) (E*δ*(L:ℝ)^18))
    (k : Matches V (rate L b) t q q P G (C*(L:ℝ)^12) (E*δ*(L:ℝ)^18))
    (hw : Paid L (rate L b) t (coeff (F*G)) (C*(L:ℝ)^12))
    (hb : 0 < b) (hc : 0 ≤ C) (he : 0 ≤ E) (hδ : 0 ≤ δ) (hv : loops V.A δ)
    (ht : 1 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (hs : δ*(L:ℝ)^18 ≤ 1) :
    Matches V (rate L b) t p q (X*P) (F*G) (C*(L:ℝ)^12) (productCost b C E*δ*(L:ℝ)^30) :=
  ⟨hw,h.scale (d:=6) k hb hc he hδ hv ht hi hj hj le_rfl (small18 hδ hs)⟩

theorem gram_compare
    (h : Matches V (rate L b) t p q X F (C*(L:ℝ)^12) (E*δ*(L:ℝ)^18))
    (k : Matches V (rate L b) t q q P G (C*(L:ℝ)^12) (E*δ*(L:ℝ)^18))
    (hw : Paid L (rate L b) t (coeff (F*G)) (C*(L:ℝ)^12))
    (hb : 0 < b) (hc : 0 ≤ C) (he : 0 ≤ E) (hδ : 0 ≤ δ) (hv : loops V.A δ)
    (ht : 1 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (hs : δ*(L:ℝ)^18 ≤ 1) :
    let W := X*P
    let W₀ := F*G
    Both (weight m (rate L b) p p) (W*Wᴴ-lift V p p (coeff (W₀*W₀ᴴ)))
        (gramCost b C E*δ*(L:ℝ)^42) ∧
    Both (weight m (rate L b) q q)
      ((Wᴴ*W+1-P)-lift V q q (coeff (W₀ᴴ*W₀+1-G)))
        (gramCost b C E*δ*(L:ℝ)^42) := by
  intro W W₀
  have hW := occupied_row h k hw hb hc he hδ hv ht hi hj hs
  have hE := productCost_nonneg b hc he
  have hT := hW.scale (d:=18) hW.star hb hc hE hδ hv ht hi hj hi (by decide) hs
  have hS := hW.star.scale (d:=18) hW hb hc hE hδ hv ht hj hi hj (by decide) hs
  have hi' : (Fintype.card I : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  have hα := (rate_pos (L:=L) hb).le
  have hS₀ := hw.star.conv hw hα ht hi'
  rw [coeff_product hw.star hw hα ht hi'] at hS₀
  constructor
  · exact hT.mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) hδ) (by positivity))
  · have hP := hS.add k.error.neg (fun _ _ => (Real.exp_pos _).le)
    have ex : Wᴴ*W+1-P-lift V q q (coeff (W₀ᴴ*W₀+1-G)) =
        Wᴴ*W-lift V q q (coeff (W₀ᴴ*W₀)) + -(P-lift V q q (coeff G)) := by
      rw [lift_complete V q hα (zero_le_one.trans ht) hj hS₀ k.paid]
      abel
    rw [ex]
    refine hP.mono ?_
    unfold gramCost
    rw [add_mul,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ width
      (by decide : 18 ≤ 42)) (mul_nonneg he hδ))

omit [Fintype I] [DecidableEq J] in
theorem occupied_target (X : Matrix I J ℂ) (P : Matrix J J ℂ) (hp : P*P=P) (hh : Pᴴ=P) :
    (X*P)*(X*P)ᴴ = X*P*Xᴴ := by
  rw [conjTranspose_mul,hh,←Matrix.mul_assoc,Matrix.mul_assoc X P,hp]

theorem occupied_source (X : Matrix I J ℂ) (P : Matrix J J ℂ) (hh : Pᴴ=P) :
    (X*P)ᴴ*(X*P)+1-P = P*Xᴴ*X*P+1-P := by
  rw [conjTranspose_mul,hh,← Matrix.mul_assoc]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.gramCost
#print axioms XuGap.MagneticGrid.SignedCell.gramCost_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.occupied_row
#print axioms XuGap.MagneticGrid.SignedCell.gram_compare
#print axioms XuGap.MagneticGrid.SignedCell.occupied_target
#print axioms XuGap.MagneticGrid.SignedCell.occupied_source
