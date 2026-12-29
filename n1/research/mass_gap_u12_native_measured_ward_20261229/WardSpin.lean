import XuGap.WardFrame
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The quadratic insertion on centered symbols

A rank-two term already contains multiplication, trace, transport
and the second deletion. Its commutator sees the equation row alone.
-/

noncomputable section
namespace XuGap.Measured.Frame

open Finset
variable {R X E I J : Type*} [CommRing R] [AddCommGroup X]
    [AddCommGroup E] [Module R E] (P : Frame R X E)

def Z (u : X) : E →ₗ[R] E := -P.C u + P.A u

def spin (u v : X) : E →ₗ[R] E := (P.Z u).comp (P.Z v)

theorem spin_parts (u v : X) (x : E) :
    P.spin u v x = P.C u (P.C v x) - P.k v u • x -
      P.C u (P.A v x) + P.C v (P.A u x) + P.A u (P.A v x) := by
  simp only [spin,Z,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.neg_apply,
    map_add,map_neg,P.ac]
  abel

theorem Z_cross (u : X) (f r : I → X) (i : I) (x : E) :
    P.Z u (P.entry f r i x) = P.k (f i) u • x - P.entry f r i (P.Z u x) := by
  simp only [Z,entry,LinearMap.add_apply,LinearMap.neg_apply,map_add,map_neg]
  rw [P.cc u (r i),P.aa u (f i + r i),P.ac (r i) u,P.ac u (f i + r i),
    P.add u (f i),P.skew u (f i),P.skew u (r i)]
  simp only [add_smul,sub_smul,neg_smul]
  abel

theorem spin_cross (u v : X) (f r : I → X) (i : I) (x : E) :
    P.spin u v (P.entry f r i x) = P.entry f r i (P.spin u v x) +
      (P.k (f i) v • P.Z u x - P.k (f i) u • P.Z v x) := by
  rw [spin,LinearMap.comp_apply,LinearMap.comp_apply,P.Z_cross,map_sub,
    map_smul,P.Z_cross]
  abel

def rotation (s : Finset J) (a : J → R) (u v : J → X) : E →ₗ[R] E :=
  ∑ j ∈ s, a j • P.spin (u j) (v j)

theorem rotation_cross (s : Finset J) (a : J → R) (u v : J → X)
    (f r : I → X) (i : I) (x : E) :
    P.rotation s a u v (P.entry f r i x) = P.entry f r i (P.rotation s a u v x) +
      ∑ j ∈ s, a j • (P.k (f i) (v j) • P.Z (u j) x - P.k (f i) (u j) • P.Z (v j) x) := by
  simp only [rotation,LinearMap.sum_apply,LinearMap.smul_apply,P.spin_cross,
    smul_add,sum_add_distrib,map_sum,map_smul]

variable [Module R X]

structure Linear : Prop where
  C_add : ∀ u v, P.C (u + v) = P.C u + P.C v
  C_scale : ∀ c : R, ∀ v, P.C (c • v) = c • P.C v
  A_add : ∀ u v, P.A (u + v) = P.A u + P.A v
  A_scale : ∀ c : R, ∀ v, P.A (c • v) = c • P.A v

def ZLinear (h : P.Linear) : X →ₗ[R] E →ₗ[R] E where
  toFun := P.Z
  map_add' u v := by rw [Z,Z,Z,h.C_add,h.A_add]; abel
  map_smul' c u := by
    change P.Z (c • u) = c • P.Z u
    rw [Z,Z,h.C_scale,h.A_scale,smul_add,smul_neg]

def drift (s : Finset J) (a : J → R) (u v : J → X) (f : X) : X :=
  ∑ j ∈ s, a j • (P.k f (v j) • u j - P.k f (u j) • v j)

theorem rotation_drift (h : P.Linear) (s : Finset J) (a : J → R) (u v : J → X)
    (f r : I → X) (i : I) (x : E) :
    P.rotation s a u v (P.entry f r i x) = P.entry f r i (P.rotation s a u v x) +
      P.Z (P.drift s a u v (f i)) x := by
  rw [P.rotation_cross]
  congr 1
  change _ = P.ZLinear h (P.drift s a u v (f i)) x
  simp only [drift,map_sum,map_smul,map_sub,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.sub_apply]
  rfl

#print axioms XuGap.Measured.Frame.Z
#print axioms XuGap.Measured.Frame.spin
#print axioms XuGap.Measured.Frame.spin_parts
#print axioms XuGap.Measured.Frame.Z_cross
#print axioms XuGap.Measured.Frame.spin_cross
#print axioms XuGap.Measured.Frame.rotation
#print axioms XuGap.Measured.Frame.rotation_cross
#print axioms XuGap.Measured.Frame.Linear
#print axioms XuGap.Measured.Frame.ZLinear
#print axioms XuGap.Measured.Frame.drift
#print axioms XuGap.Measured.Frame.rotation_drift

end XuGap.Measured.Frame
