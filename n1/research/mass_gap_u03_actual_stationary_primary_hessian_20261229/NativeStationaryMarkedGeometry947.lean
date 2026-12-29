import XuGap.NativeStationaryInheritanceWeight947
namespace XuGap.NativeStationaryMarkedGeometry947
noncomputable section
open scoped BigOperators
open XuGap.NativeStationaryInheritanceWeight947
variable {X:Type*}

def markedRadius (d:X→X→ℝ) (x y:X) (e:List X):ℝ:=d x y+(e.map (d x)).sum

theorem marked_radius_nonneg (d:X→X→ℝ) (hd:∀ x y,0 ≤ d x y) (x y:X) (e:List X):
    0 ≤ markedRadius d x y e:=by
  unfold markedRadius
  exact add_nonneg (hd x y) (List.sum_nonneg (by intro a ha;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha;exact hd x z))

/-- The second factor's every ordered retained mark is rebased
through the same intermediate endpoint. All marks, including tied
identical physical link indices, are retained in the concatenation. -/
theorem marked_product_radius (d:X→X→ℝ)
    (hd:∀ x y,0 ≤ d x y) (htri:∀ x y z,d x z ≤ d x y+d y z)
    (x y z:X) (e f:List X):
    markedRadius d x z (e++f) ≤ ((f.length+1:ℕ):ℝ)*markedRadius d x y e+markedRadius d y z f:=by
  have hsum:(f.map (d x)).sum ≤ (f.length:ℝ)*d x y+(f.map (d y)).sum:=by
    induction f with
    | nil=>simp
    | cons a f ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith [htri x y a]
  have he0:0 ≤ (e.map (d x)).sum:=List.sum_nonneg (by intro a ha;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp ha;exact hd x w)
  unfold markedRadius
  simp only [List.map_append,List.sum_append,Nat.cast_succ]
  nlinarith only [htri x y z,hsum,mul_nonneg (Nat.cast_nonneg (α:=ℝ) f.length) he0]

theorem marked_reverse_radius (d:X→X→ℝ) (hd:∀ x y,0 ≤ d x y)
    (hsym:∀ x y,d x y=d y x) (htri:∀ x y z,d x z ≤ d x y+d y z)
    (x y:X) (e:List X):
    markedRadius d y x e ≤ ((e.length+1:ℕ):ℝ)*markedRadius d x y e:=by
  have hsum:(e.map (d y)).sum ≤ (e.length:ℝ)*d x y+(e.map (d x)).sum:=by
    induction e with
    | nil=>simp
    | cons a e ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith [htri y x a,hsym y x]
  have he0:0 ≤ (e.map (d x)).sum:=List.sum_nonneg (by intro a ha;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp ha;exact hd x w)
  unfold markedRadius
  rw [hsym y x]
  push_cast
  nlinarith only [hsum,mul_nonneg (Nat.cast_nonneg (α:=ℝ) e.length) he0]

/-- Fixed k ≤ 2 connected product costs at most a single factor 3
from one rebasing and a stronger input rate 3a on the first factor.
This rate is used only in the generated finite H_k construction,
not repeatedly on the inherited RG transport. -/
theorem marked_product_weight (d:X→X→ℝ)
    (hd:∀ x y,0 ≤ d x y) (htri:∀ x y z,d x z ≤ d x y+d y z)
    (a:ℝ) (ha:0 ≤ a) (x y z:X) (e f:List X) (hF:f.length ≤ 2):
    rootedWeight a (markedRadius d x z (e++f)) ≤ 
      3*rootedWeight (3*a) (markedRadius d x y e)*rootedWeight a (markedRadius d y z f):=by
  let m:=markedRadius d x y e
  let n:=markedRadius d y z f
  have hm:0 ≤ m:=marked_radius_nonneg d hd x y e
  have hn:0 ≤ n:=marked_radius_nonneg d hd y z f
  have h0:=marked_product_radius d hd htri x y z e f
  have hf:((f.length+1:ℕ):ℝ) ≤ 3:=by exact_mod_cast (show f.length+1 ≤ 3 by omega)
  have he:markedRadius d x z (e++f) ≤ 3*m+n:=by
    exact h0.trans (add_le_add_right (mul_le_mul_of_nonneg_right hf hm) _)
  have hw:rootedWeight a (3*m) ≤ 3*rootedWeight (3*a) m:=by
    unfold rootedWeight
    rw [show a*(3*m)=(3*a)*m by ring]
    have h:=mul_le_mul_of_nonneg_right (show 1+3*m ≤ 3*(1+m) by linarith) (Real.exp_nonneg ((3*a)*m))
    exact h.trans_eq (by ring)
  calc
    _ ≤ rootedWeight a (3*m+n):=rootedWeight_mono a _ _ ha
      (marked_radius_nonneg d hd x z (e++f)) he
    _ ≤ rootedWeight a (3*m)*rootedWeight a n:=rootedWeight_add a _ _ (by positivity) hn
    _ ≤ _:=mul_le_mul_of_nonneg_right hw (rootedWeight_nonneg a n hn)

end
end XuGap.NativeStationaryMarkedGeometry947
#print axioms XuGap.NativeStationaryMarkedGeometry947.marked_radius_nonneg
#print axioms XuGap.NativeStationaryMarkedGeometry947.marked_product_radius
#print axioms XuGap.NativeStationaryMarkedGeometry947.marked_reverse_radius
#print axioms XuGap.NativeStationaryMarkedGeometry947.marked_product_weight
