import LocalBounds.Transpose

/-!
Compatibility of the Pauli-coordinate projection and the real hook.
The factor 1/2 in the metric and 2 in the contracted trace cancel.
-/

noncomputable section
namespace XuGap.Cartesian

open D1
open Hook (I)

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem map_cart (L : V →ₗ[ℂ] W) (f : Vec → V) (i : I) :
    L (cart f i) = cart (fun u => L (f u)) i := by
  unfold cart
  split_ifs <;> simp only [map_smul, map_add, map_sub]

theorem flip (F : Vec → Vec → V) (i j : I) :
    cart (fun u => cart (F u) j) i = cart (fun v => cart (fun u => F u v) i) j := by
  unfold cart
  split_ifs <;> module

theorem add (f g : Vec → V) (i : I) :
    cart (fun u => f u + g u) i = cart f i + cart g i := by
  unfold cart
  split_ifs <;> module

theorem sub (f g : Vec → V) (i : I) :
    cart (fun u => f u - g u) i = cart f i - cart g i := by
  unfold cart
  split_ifs <;> module

theorem sc (c : ℂ) (f : Vec → V) (i : I) :
    cart (fun u => c • f u) i = c • cart f i := by
  unfold cart
  split_ifs <;> module

private theorem vec (c : Vec → ℂ) (v : V) (i : I) :
    cart (fun u => c u • v) i = cart c i • v := by
  unfold cart
  split_ifs <;> simp only [smul_eq_mul, mul_smul, add_smul, sub_smul]

theorem comp (X : Three V) (i j k : I) :
    cart3 (fun u v w => X v w u) i j k = cart3 X j k i := by
  unfold cart3
  rw [flip (fun u v => cart (fun w => X v w u) k) i j]
  simp_rw [flip (fun u w => X _ w u) i k]

theorem swap (X : Three V) (i j k : I) :
    cart3 (fun u v w => X v u w) i j k = cart3 X j i k :=
  flip (fun u v => cart (X v u) k) i j

private theorem metric (i j : I) : cart2 D1.g i j = (1/2 : ℂ) * (Hook.g i j : ℂ) := by
  have four : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    norm_num [cart2,cart,D1.g,D1.eps,Hook.g,Hook.sg,smul_eq_mul,Complex.I_mul_I, show (0:I) ≠ 1 by decide,
      show (0:I) ≠ 2 by decide,
      show (0:I) ≠ 3 by decide,
      show (1:I) ≠ 0 by decide,
      show (1:I) ≠ 2 by decide,
      show (1:I) ≠ 3 by decide,
      show (2:I) ≠ 0 by decide,
      show (2:I) ≠ 1 by decide,
      show (2:I) ≠ 3 by decide,
      show (3:I) ≠ 0 by decide,
      show (3:I) ≠ 1 by decide,
      show (3:I) ≠ 2 by decide]
  all_goals
    ring_nf
    norm_num [Complex.I_sq]

private theorem gcart (x : Vec → V) (i j k : I) :
    cart3 (fun u v w => D1.g v w • x u) i j k =
      ((1/2 : ℂ) * (Hook.g j k : ℂ)) • cart x i := by
  rw [← metric]
  simp only [cart3,cart2,vec,sc]

private theorem contraction (F : Vec → Vec → V) :
    F (0,0) (1,1) - F (0,1) (1,0) - F (1,0) (0,1) + F (1,1) (0,0) =
    (2:ℂ) • (cart2 F 0 0 - cart2 F 1 1 - cart2 F 2 2 - cart2 F 3 3) := by
  have ii : Complex.I/2 * (Complex.I/2) = -1/4 := by
    rw [div_mul_div_comm, Complex.I_mul_I]
    norm_num
  simp [cart2, cart, smul_sub,smul_smul,ii]
  module

private theorem trace_cart (X : Three V) (i : I) :
    cart (D1.tr X) i = (2:ℂ) •
      (cart3 X i 0 0 - cart3 X i 1 1 - cart3 X i 2 2 - cart3 X i 3 3) := by
  have h : D1.tr X = fun u => (2:ℂ) •
      (cart2 (X u) 0 0 - cart2 (X u) 1 1 - cart2 (X u) 2 2 - cart2 (X u) 3 3) :=
    funext fun u => contraction (X u)
  rw [h]
  simp only [cart3,cart2,sc,sub]

theorem map_project (L : V →ₗ[ℂ] W) (X : Three V) (i j k : I) :
    L (cart3 (D1.project X) i j k) =
    cart3 (D1.project (fun u v w => L (X u v w))) i j k := by
  simp only [cart3,map_cart,D1.project,D1.skew,D1.tr,map_sub,map_add,map_smul]

theorem map_three (L : V →ₗ[ℂ] W) (X : Three V) (i j k : I) :
    L (cart3 X i j k) = cart3 (fun u v w => L (X u v w)) i j k := by
  simp only [cart3,map_cart]

section Real
variable [Module ℝ V] [IsScalarTower ℝ ℂ V]

theorem real_scale (a : ℝ) (v : V) : (a : ℂ) • v = a • v := IsScalarTower.algebraMap_smul ℂ a v

private theorem skew_cart (X : Three V) (i j k : I) :
    cart3 (skew X) i j k = Transpose.alt (cart3 X) i j k := by
  have e : (1/2:ℂ) = ((1/2:ℝ) : ℂ) := by norm_num
  rw [Transpose.alt, ← swap X i j k]
  simp only [cart3,skew,sub,sc]
  rw [e,real_scale]

private theorem tr_skew (X : Three V) (i : I) :
    cart (D1.tr (skew X)) i = (2:ℂ) • Transpose.right (Transpose.alt (cart3 X)) i := by
  rw [trace_cart]
  simp only [skew_cart,Transpose.right,Fin.sum_univ_succ]
  norm_num [Hook.sg]
  simp [sub_eq_add_neg,add_assoc]

private theorem metric_tr (X : Three V) (i j k : I) :
    cart3 (fun u v w => D1.g v w • D1.tr (skew X) u) i j k =
    -(Hook.g j k • Transpose.left (Transpose.alt (cart3 X)) i) := by
  have e : Transpose.right (Transpose.alt (cart3 X)) i =
      -Transpose.left (Transpose.alt (cart3 X)) i := by
    simp only [Transpose.left,Transpose.right,Transpose.alt,← Finset.sum_neg_distrib,
      ← smul_neg,neg_sub]
  rw [gcart,tr_skew,e,smul_smul,show (1/2:ℂ) * (Hook.g j k : ℂ) * 2 =
      (Hook.g j k : ℂ) by ring,smul_neg,real_scale]

theorem project_cart (X : Three V) (i j k : I) :
    cart3 (D1.project X) i j k = Transpose.proj (cart3 X) i j k := by
  let A := skew X
  let B : Three V := fun u v w => D1.g v w • D1.tr A u
  have h : cart3 (D1.project X) i j k = cart3 A i j k -
      (1/3:ℂ) • (cart3 A i j k + cart3 (fun u v w => A v w u) i j k +
        cart3 (fun u v w => A w u v) i j k) -
      (1/3:ℂ) • (cart3 B i j k - cart3 (fun u v w => B v u w) i j k) := by
    simp only [cart3,D1.project,A,B,add,sub,sc]
  rw [h,comp A,comp (fun u v w => A v w u),comp A,swap B,Transpose.proj_at]
  have e : (1/3:ℂ) = ((1/3:ℝ) : ℂ) := by norm_num
  simp only [A,B,skew_cart,metric_tr, e, real_scale,neg_sub_neg]
end Real

#print axioms XuGap.Cartesian.map_cart
#print axioms XuGap.Cartesian.flip
#print axioms XuGap.Cartesian.map_project
#print axioms XuGap.Cartesian.map_three
#print axioms XuGap.Cartesian.project_cart
#print axioms XuGap.Cartesian.real_scale
#print axioms XuGap.Cartesian.sc
#print axioms XuGap.Cartesian.add
#print axioms XuGap.Cartesian.sub
#print axioms XuGap.Cartesian.comp
#print axioms XuGap.Cartesian.swap
end XuGap.Cartesian
