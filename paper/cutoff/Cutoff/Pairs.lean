import Cutoff.FieldNorm

/-! # A positive square controlling hopping between two disjoint fermion pairs -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

omit [PartialOrder E] [StarOrderedRing E] in
lemma block_diagonal {A B : E} (d : B * (star B * B) = B)
    (a : Commute A B) (b : Commute A (star B)) :
    star (A * (1-star B * B)) * (A * (1-star B * B)) =
      star A * A - (star A * A) * (star B * B) := by
  have i : star B * B * (star B * B) = star B * B := by rw [mul_assoc (star B) B,d]
  have u : Commute (1-star B * B) (star A * A) := by
    have w := b.mul_right a
    have w' := a.star_star.mul_right b.star_left
    exact (Commute.one_left _).sub_left (w'.symm.mul_right w.symm)
  have j : (1-star B * B) * (1-star B * B) = 1-star B * B := by
    rw [sub_mul,one_mul,mul_sub,mul_one,i,sub_self,sub_zero]
  rw [star_mul,star_sub,star_one,star_mul,star_star,mul_assoc,← mul_assoc (star A) A,
    ← mul_assoc,u.eq,mul_assoc,j,
    mul_sub,mul_one]

omit [PartialOrder E] [StarOrderedRing E] in
lemma block_off {A B : E} (x : A * A = 0) (y : B * B = 0)
    (a : Commute A B) (b : Commute A (star B)) :
    star (A * (1-star B * B)) * (B * (1-star A * A)) = star A * B := by
  have p : star A * (1-star A * A) = star A := by
    rw [mul_sub,mul_one,← mul_assoc,← star_mul,x,star_zero,zero_mul,sub_zero]
  have q : (1-star B * B) * B = B := by rw [sub_mul,one_mul,mul_assoc,y,mul_zero,sub_zero]
  have r := (Commute.one_left (star A)).sub_left (a.star_star.symm.mul_left b.star_left.symm)
  have t := (Commute.one_right B).sub_right (b.star_left.symm.mul_right a.symm)
  rw [star_mul,star_sub,star_one,star_mul,star_star,r.eq,mul_assoc,← mul_assoc _ B,q,t.eq,
    ← mul_assoc,p]

lemma block_cost {A B : E} (x : A * A = 0) (y : B * B = 0)
    (p : A * (star A * A) = A) (q : B * (star B * B) = B)
    (a : Commute A B) (b : Commute A (star B)) :
    0 ≤ star A * A - (star A * A) * (star B * B) +
        (star B * B - (star B * B) * (star A * A)) - star A * B - star B * A := by
  have z := star_mul_self_nonneg (A * (1-star B * B) - B * (1-star A * A))
  rw [star_sub,sub_mul,mul_sub (star (A * _)),mul_sub (star (B * _)),block_diagonal q a b,block_diagonal p a.symm
    b.star_left.symm,block_off x y a b,block_off y x a.symm b.star_left.symm] at z
  convert z using 1
  abel

end Paper.CutComparison
end

/-! ## Three independent nilpotent partial isometries have sum of norm at most two -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

omit [PartialOrder E] [StarOrderedRing E] in
lemma pair_idem {A : E} (h : A * (star A * A) = A) :
    star A * A * (star A * A) = star A * A := by rw [mul_assoc (star A) A,h]

lemma three_bound (v : Fin 3 → E)
    (s : ∀ i, v i * v i = 0)
    (p : ∀ i, v i * (star (v i) * v i) = v i)
    (c : ∀ i j, Commute (v i) (v j))
    (d : ∀ i j, i ≠ j → Commute (v i) (star (v j))) :
    ‖∑ i, v i‖ ≤ 2 := by
  have h (i j) (e : i ≠ j) := block_cost (s i) (s j) (p i) (p j) (c i j) (d i j e)
  let X := star (v 0) * v 0 + star (v 1) * v 1 + star (v 2) * v 2 - (1+1)
  have k : star X = X := by simp [X]
  have g := star_mul_self_nonneg X
  rw [k] at g
  have z : 0 ≤ 4 - star (∑ i, v i) * (∑ i, v i) := by
    have a := add_nonneg (add_nonneg (h 0 1 (by decide)) (h 0 2 (by decide)))
      (add_nonneg (h 1 2 (by decide)) g)
    convert a using 1
    have r : (4:E) = 1+1+1+1 := by norm_num
    simp only [Fin.sum_univ_three,r,X,star_add,add_mul,mul_add,sub_mul,mul_sub,
      one_mul,mul_one,pair_idem (p _)]
    abel
  have r := (CStarAlgebra.norm_le_natCast_iff_of_nonneg _ 4
    (star_mul_self_nonneg (∑ i, v i))).mpr (by simpa using sub_nonneg.mp z)
  rw [CStarRing.norm_star_mul_self] at r
  norm_num at r
  nlinarith

end Paper.CutComparison
end

/-! ## The two-pair vector attains the upper bound for three pairs -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {E : Type*} [CStarAlgebra E]
variable (v : Fin 3 → E) (s : ∀ i, v i * v i = 0)
    (c : ∀ i j, Commute (v i) (v j))
    (d : ∀ i j, i ≠ j → Commute (v i) (star (v j)))
    (L : E) (a : ∀ i, v i * L = 0) (b : ∀ i, v i * (star (v i) * L) = L)

include d a b in
lemma first_pair (i j : Fin 3) : v i * (star (v j) * L) = if i = j then L else 0 := by
  by_cases h : i = j
  · subst i; rw [b,if_pos rfl]
  rw [← mul_assoc,(d i j h).eq,mul_assoc,a,mul_zero,if_neg h]

include s c d a b in
lemma second_pair (i j k : Fin 3) :
    v i * (star (v j) * (star (v k) * L)) =
      if j = k then 0 else
        if i = j then star (v k) * L else if i = k then star (v j) * L else 0 := by
  by_cases h : j = k
  · subst k
    rw [← mul_assoc (star (v j)),← star_mul,s,star_zero,zero_mul,mul_zero,if_pos rfl]
  rw [if_neg h]
  by_cases e : i = j
  · subst i
    rw [if_pos rfl,← mul_assoc (star (v j)),(c j k).star_star.eq,mul_assoc (star (v k)),
      ← mul_assoc,(d j k h).eq,mul_assoc,b]
  rw [if_neg e,← mul_assoc,(d i j e).eq,mul_assoc,first_pair v d L a b]
  split <;> simp

include s c d a b in
theorem three_lower (u : L ≠ 0) : 2 ≤ ‖∑ i, v i‖ := by
  let T := ∑ i, v i
  have w : T * (star T * L) = (3:ℂ) • L := by
    rw [show (3:ℂ) = 1+1+1 by norm_num,add_smul,add_smul,one_smul]
    simp only [T,Fin.sum_univ_three,star_add,add_mul,mul_add,first_pair v d L a b]
    simp (config := {decide := true})
  have z : star T * L ≠ 0 := by
    intro e
    rw [e,mul_zero] at w
    exact (smul_ne_zero (by norm_num : (3:ℂ) ≠ 0) u) w.symm
  have r : T * star T * (star T * L) = (4:ℂ) • (star T * L) := by
    rw [mul_assoc]
    rw [show (4:ℂ) = 1+1+1+1 by norm_num,add_smul,add_smul,add_smul,one_smul]
    simp only [T,Fin.sum_univ_three,star_add,add_mul,mul_add,second_pair v s c d L a b]
    simp (config := {decide := true})
    abel
  have q := norm_mul_le (T * star T) (star T * L)
  rw [r,norm_smul,CStarRing.norm_self_mul_star] at q
  have m := le_of_mul_le_mul_right q (norm_pos_iff.mpr z)
  norm_num at m
  change 2 ≤ ‖T‖
  nlinarith [norm_nonneg T]

end Paper.CutComparison
end

/-! ## Products of two distinct canonical modes are nilpotent partial isometries -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {E : Type*} [CStarAlgebra E]

lemma even_commute {A B T : E} (a : A * T = -(T * A)) (b : B * T = -(T * B)) :
    Commute (A * B) T := by
  change _ * _ = _ * _
  rw [mul_assoc,b,mul_neg,← mul_assoc,a,neg_mul,neg_neg,mul_assoc]

lemma single_partial {A : E} (a : A * A = 0) (t : A * star A + star A * A = 1) :
    A * (star A * A) = A := by
  rw [eq_sub_of_add_eq' t,mul_sub,mul_one,← mul_assoc,a,zero_mul,sub_zero]

lemma pair_partial {A B : E}
    (p : A * (star A * A) = A) (q : B * (star B * B) = B)
    (a : A * B = -(B * A)) (b : A * star B = -(star B * A)) :
    (A * B) * (star (A * B) * (A * B)) = A * B := by
  have c : star B * A = -(A * star B) := by rw [b,neg_neg]
  have d : B * A = -(A * B) := by rw [a,neg_neg]
  have r := (even_commute d c).symm
  calc
    _ = (A * (B * star B)) * (star A * A) * B := by simp only [star_mul,mul_assoc]
    _ = _ := by
      rw [r.eq,mul_assoc (B * star B) A,p,← r.eq,mul_assoc, mul_assoc B,q]

lemma pair_reference {A B L : E} (a : A * L = 0) (b : B * L = 0)
    (t : A * star A + star A * A = 1) (v : B * star B + star B * B = 1)
    (e : B * star A = -(star A * B)) :
    (A * B) * (star (A * B) * L) = L := by
  have h : B * (star A * L) = 0 := by rw [← mul_assoc,e,neg_mul,mul_assoc,b,mul_zero,neg_zero]
  have k : B * (star B * (star A * L)) = star A * L := by
    rw [← mul_assoc,eq_sub_of_add_eq v,sub_mul,one_mul,mul_assoc,h,mul_zero,sub_zero]
  rw [star_mul,mul_assoc,mul_assoc (star B),k,← mul_assoc,eq_sub_of_add_eq t,sub_mul,
    one_mul,mul_assoc,a,mul_zero,sub_zero]

end Paper.CutComparison
end

/-! ## The native reference is annihilated by all physical projected modes -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
attribute [local instance] opCStarAlgebra
variable (k : Lattice N)

lemma native_kill (i : Component N) : nativeSource k (gen i) * lineOp (tickA N) = 0 := by
  have e := reference_intertwine (fun _ : Site N => basisKet (default : Aux))
  rw [touchP] at e
  rw [native_split,touchP,projected_reference _ _ e,body_subst,body_gen,zero_smul]

lemma line_nonzero (N : ℕ+) : lineOp (tickA N) ≠ 0 := by
  intro e
  have d := (reference_vector N).1
  rw [e,act_zero] at d
  have p := (reference_vector N).2
  rw [← d,norm_zero] at p
  exact zero_ne_one p

lemma native_swap (i j : Component N) :
    nativeSource k (gen i) * nativeSource k (gen j) =
      -(nativeSource k (gen j) * nativeSource k (gen i)) := by
  rw [← map_mul,gen_swap,map_neg,map_mul]

lemma native_sq (i : Component N) :
    nativeSource k (gen i) * nativeSource k (gen i) = 0 := by rw [← map_mul,gen_sq,map_zero]

lemma native_mixed (i : Component N) : nativeSource k (gen i) * star (nativeSource k (gen i)) +
    star (nativeSource k (gen i)) * nativeSource k (gen i) = 1 :=
  (native_car k i i).trans (if_pos rfl)

lemma native_switch (i j : Component N) (h : i ≠ j) :
    nativeSource k (gen i) * star (nativeSource k (gen j)) =
      -(star (nativeSource k (gen j)) * nativeSource k (gen i)) :=
  eq_neg_of_add_eq_zero_left ((native_car k i j).trans (if_neg h))

lemma native_partial (i : Component N) :
    nativeSource k (gen i) * (star (nativeSource k (gen i)) * nativeSource k (gen i)) =
      nativeSource k (gen i) := single_partial (native_sq k i) (native_mixed k i)

lemma native_pair_sq (i j : Component N) : nativeSource k (gen i) * nativeSource k (gen j) *
    (nativeSource k (gen i) * nativeSource k (gen j)) = 0 := by
  rw [← mul_assoc,mul_assoc _ (nativeSource k (gen j)),native_swap k j i,mul_neg,← mul_assoc,
    native_sq,zero_mul,neg_zero,zero_mul]

end Paper.CutComparison
end

/-! ## Exact norm of a three-color pair with two distinct spin labels -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
attribute [local instance] opCStarAlgebra
open scoped MatrixOrder
variable (k x : Lattice N)

theorem colour_sum_norm (α β : Fin 4) (h : α ≠ β) :
    ‖∑ c : Fin 3, nativeSource k (gen (x,α,c)) * nativeSource k (gen (x,β,c))‖ = 2 := by
  let A (i : Fin 3) := nativeSource k (gen (x,α,i))
  let B (i : Fin 3) := nativeSource k (gen (x,β,i))
  let v (i : Fin 3) := A i * B i
  let L := lineOp (tickA N)
  have s (i : Fin 3) : v i * v i = 0 := native_pair_sq k _ _
  have c (i j : Fin 3) : Commute (v i) (v j) :=
    (even_commute (native_swap k _ _) (native_swap k _ _)).mul_right
      (even_commute (native_swap k _ _) (native_swap k _ _))
  have d (i j : Fin 3) (q : i ≠ j) : Commute (v i) (star (v j)) := by
    unfold v A B
    rw [star_mul]
    apply Commute.mul_right <;> apply even_commute <;> apply native_switch <;> simp [q]
  have a (i : Fin 3) : v i * L = 0 := by
    dsimp only [v,B,L]
    rw [Matrix.mul_assoc,native_kill,Matrix.mul_zero]
  have p (i : Fin 3) : v i * (star (v i) * v i) = v i :=
    pair_partial (native_partial k _) (native_partial k _) (native_swap k _ _)
      (native_switch k _ _ (by simp [h]))
  have b (i : Fin 3) : v i * (star (v i) * L) = L :=
    pair_reference (native_kill k _) (native_kill k _) (native_mixed k _) (native_mixed k _)
      (native_switch k _ _ (by simp [Ne.symm h]))
  exact (three_bound v s p c d).antisymm (three_lower v s c d L a b (line_nonzero N))

end Paper.CutComparison
end

/-! ## Spin reduction in the two chiralities with the original order -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
attribute [local instance] opCStarAlgebra
open scoped MatrixOrder
variable (k x : Lattice N)

lemma spin_contraction (u : Bool) (α β : Fin 4) :
    (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) α β =
      (if α = (if u then 0 else 3) ∧ β = (if u then 1 else 2) then (1:ℂ) else 0) -
      (if α = (if u then 1 else 2) ∧ β = (if u then 0 else 3) then (1:ℂ) else 0) := by
  fin_cases α <;> fin_cases β <;> cases u <;>
    simp (config := {decide := true}) [chargeConj,gammaFive,Matrix.mul_apply,
      Fin.sum_univ_four,Matrix.one_apply] <;> norm_num

lemma two_spin (u : Bool) :
    plainBilinear x u = (2:ℂ) • ∑ c : Fin 3,
      gen (x,if u then 0 else 3, c) * gen (x,if u then 1 else 2, c) := by
  rw [two_smul]
  simp only [plainBilinear,generator_eq,spin_contraction]
  cases u <;> simp (config := {decide := true}) [Fin.sum_univ_four]
  · simp_rw [gen_swap (x,(2 : Fin 4),_) (x,(3 : Fin 4),_)]
    simp
  · simp_rw [gen_swap (x,(1 : Fin 4),_) (x,(0 : Fin 4),_)]
    simp

theorem bilinear_norm (U : GaugeField (N*2)) (u : Bool) :
    ‖contactMark k (latticeField x U (.bilinear u))‖ = 4 := by
  rw [mark_bilinear,two_spin,map_smul,map_sum]
  simp only [map_mul]
  rw [norm_smul,colour_sum_norm k x _ _ (by cases u <;> decide)]
  norm_num

end Paper.CutComparison
end
