import Paper.Bilinear

/-! # Contact-free differentiation of separated chiral bilinears

The derivative acts on the auxiliary copy. It kills every polynomial
on the second copy and every sheared generator based at another site.
The physical bilinear includes the constant subtraction.
-/
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
namespace Paper.Occupied
open Matrix
noncomputable section
variable {N : ℕ+}

theorem shear_second_gen {n : Type*} [Fintype n] [DecidableEq n] (p : n) :
    subst second (gen p) = (gen (Sum.inr p) : Grass (n ⊕ n)) := by
  rw [subst_gen]
  simp [second,Matrix.one_apply]

theorem shear_first_gluino (p : Component N) :
    subst shear (subst first (gluino p)) = gen (Sum.inl p) + gen (Sum.inr p) := by
  change subst shear (subst first (gen p)) = _
  rw [subst_comp,subst_gen]
  simp [shear,first,fromCols_mul_fromBlocks,Matrix.one_apply]

theorem deriv_second_zero {n : Type*} [Fintype n] [DecidableEq n] (p : n) (R : Grass n) :
    deriv (Sum.inl p) (subst second R) = 0 := by
  induction R using grass_induction with
  | one => rw [map_one,deriv_one]
  | add X Y hX hY => rw [map_add,map_add,hX,hY,add_zero]
  | smul c X hX => rw [map_smul,map_smul,hX,smul_zero]
  | mul X q hX =>
    rw [map_mul,shear_second_gen,deriv_gen,if_neg (by simp),hX,zero_mul,sub_zero]

private theorem shear_append_gluino {x y : Lattice N} (hy : y ≠ x)
    (α β : Fin 4) (a b : Fin 3) {Y : Grass (Component N ⊕ Component N)}
    (hY : deriv (Sum.inl (x,α,a)) Y = 0) :
    deriv (Sum.inl (x,α,a)) (Y * subst shear (subst first (gluino (y,β,b)))) = 0 := by
  have hn : (Sum.inl (x,α,a) : Component N ⊕ Component N) ≠ Sum.inl (y,β,b) :=
    fun h => hy (congrArg Prod.fst (Sum.inl_injective h)).symm
  rw [shear_first_gluino,mul_add,map_add,deriv_gen,if_neg hn,deriv_gen,
    if_neg (by simp),hY,zero_mul,zero_mul,sub_zero,add_zero]

theorem shear_append_bilinear {x y : Lattice N} (hy : y ≠ x) (u : Bool)
    (α : Fin 4) (a : Fin 3) {Y : Grass (Component N ⊕ Component N)}
    (hY : deriv (Sum.inl (x,α,a)) Y = 0) :
    deriv (Sum.inl (x,α,a)) (Y * subst shear (subst first (plainBilinear y u))) = 0 := by
  unfold plainBilinear
  simp only [map_sum,map_smul,map_mul,Finset.mul_sum,mul_smul_comm]
  refine Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun γ _ =>
    Finset.sum_eq_zero fun b _ => ?_
  rw [← mul_assoc,shear_append_gluino hy α γ a b (shear_append_gluino hy α β a b hY),smul_zero]

theorem shear_support (v : List (Lattice N × Bool)) (R : Grassmann N)
    (x : Lattice N) (hx : ∀ p ∈ v, p.1 ≠ x) (α : Fin 4) (a : Fin 3) :
    deriv (Sum.inl (x,α,a)) (subst second R * subst shear
      (subst first ((v.map fun p => plainBilinear p.1 p.2).prod))) = 0 := by
  induction v using List.reverseRecOn with
  | nil => rw [List.map_nil,List.prod_nil,map_one,map_one,mul_one,deriv_second_zero]
  | append_singleton v p ih =>
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      map_mul (subst (first (n:=Component N))),map_mul (subst (shear (N:=N))),← mul_assoc]
    exact shear_append_bilinear (hx p (by simp)) p.2 α a
      (ih (fun t ht => hx t (List.mem_append_left _ ht)))

theorem physical_bilinear_even (x : Lattice N) (u : Bool) (V : GaugeField (N*2)) :
    subst (-1 : Matrix (Component N) (Component N) ℂ) (latticeField x V (.bilinear u)) =
      latticeField x V (.bilinear u) := by
  have hn (p : Component N) :
      subst (-1 : Matrix (Component N) (Component N) ℂ) (gluino p) = -gluino p := by
    change subst _ (gen p) = -gen p
    rw [subst_gen]
    simp [Matrix.one_apply]
  simp only [latticeField,map_sub,map_sum,map_smul,map_nsmul,map_one,map_mul,hn,neg_mul_neg]

theorem physical_bilinear_commute (x : Lattice N) (u : Bool) (V : GaugeField (N*2))
    (Z : Grassmann N) :
    Z * latticeField x V (.bilinear u) = latticeField x V (.bilinear u) * Z :=
  Subalgebra.mem_center_iff.mp (central_of_even (physical_bilinear_even x u V)) Z

theorem shear_commute (x : Lattice N) (u : Bool) (V : GaugeField (N*2))
    (Y : Grass (Component N ⊕ Component N)) :
    Y * subst second (latticeField x V (.bilinear u)) =
      subst second (latticeField x V (.bilinear u)) * Y := by
  refine Subalgebra.mem_center_iff.mp (central_of_even ?_) Y
  have h := congrArg (subst second) (physical_bilinear_even x u V)
  rw [subst_comp,Matrix.neg_mul,Matrix.one_mul] at h
  rw [subst_comp,Matrix.mul_neg,Matrix.mul_one]
  exact h

end
end Paper.Occupied
