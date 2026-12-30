import TurnPrice

/-!
# Root gauge gradients with the constant mode removed on the native periodic mesh
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology

variable [NeZero n]
def rootPoint (x z : Site n) : ℝ := (if z = x then 1 else 0) - ((n:ℝ)^4)⁻¹

omit [NeZero n] in
theorem rootPoint.value (x : Site n) : rootPoint x x = 1 - ((n:ℝ)^4)⁻¹ := by
  simp [rootPoint]

theorem rootPoint.centered (x : Site n) : ∑ z, rootPoint x z = 0 := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp [rootPoint,Finset.sum_sub_distrib,Site,hn]
  field_simp
  ring

def rootEdge (f : Site n → ℝ) (p : Link n) := f p.1 - f (headSite p)

theorem rootPoint.edge (hn : 1 < n) (x : Site n) (p : Link n) :
    rootEdge (rootPoint x) p ^ 2 = incident x p := by
  unfold rootEdge rootPoint incident
  by_cases t : p.1 = x
  · have v : headSite p ≠ x := t ▸ no_loop hn p
    rw [if_pos t,if_neg v]
    ring
  rw [if_neg t]
  split <;> ring

theorem rootPoint.energy (hn : 1 < n) (x : Site n) :
    ∑ p : Link n, rootEdge (rootPoint x) p ^ 2 = 8 := by
  simp_rw [rootPoint.edge hn]
  exact incident.total x

def rootBonds (f : Site n → ℝ) : Matrix (Link n × Fin 3) (Fin 3) ℝ :=
  fun p j => if p.2 = j then rootEdge f p.1 else 0

theorem rootBonds.inner (f g : Site n → ℝ) :
    (rootBonds f)ᴴ * rootBonds g = (∑ p, rootEdge f p * rootEdge g p) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext j k
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases e : j=k
  · subst k
    simp [rootBonds,Matrix.one_apply,ite_mul]
  simp [rootBonds,Matrix.one_apply,ite_mul,e,Ne.symm e]

theorem rootBonds.gram (hn : 1 < n) (x : Site n) :
    (rootBonds (rootPoint x))ᴴ * rootBonds (rootPoint x) =
    (8:ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [rootBonds.inner]
  simp_rw [← sq,rootPoint.energy hn]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootPoint.value
#print axioms XuGap.MagneticGrid.Centered.rootPoint.centered
#print axioms XuGap.MagneticGrid.Centered.rootPoint.edge
#print axioms XuGap.MagneticGrid.Centered.rootPoint.energy
#print axioms XuGap.MagneticGrid.Centered.rootBonds.inner
#print axioms XuGap.MagneticGrid.Centered.rootBonds.gram

/-!
# The kernel of the literal bond difference and its energy form
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualNativeHaarWeights (Index)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
theorem rootEdge.path (h : ∀ p, rootEdge f p = 0) (x : Site n) (p : List Step) :
    f (endSite p x) = f x := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    rw [endSite,ih]
    rcases a with ⟨j,b⟩
    have u (y : Site n) : f y = f (advance y j) := sub_eq_zero.mp (h (y,j))
    cases b
    · simpa [neighbor,back_forward] using u (retreat x j)
    simpa [neighbor] using (u x).symm

theorem rootEdge.constant (h : ∀ p, rootEdge f p = 0) (y z : Site n) : f z = f y := by
  let d : Index := fun i => (coord z i).val - ((coord y i).val:ℤ)
  have e : endSite (shortest d) y = z := by
    apply (nativeIndex n).injective
    funext i
    change coord (endSite (shortest d) y) i = coord z i
    rw [end_entry,shortest_end]
    simp [d]
  exact e ▸ rootEdge.path h y (shortest d)

def rootEnergy (f g : Site n → ℝ) := ∑ p, rootEdge f p * rootEdge g p

theorem rootEnergy.nonneg (f : Site n → ℝ) : 0 ≤ rootEnergy f f :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem rootEnergy.comm (f g : Site n → ℝ) : rootEnergy f g = rootEnergy g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem rootEnergy.zero (a : rootEnergy f f = 0) (b : ∑ y, f y = 0) : f = 0 := by
  have h : ∀ p, rootEdge f p = 0 := by
    intro p
    have t := (Finset.sum_eq_zero_iff_of_nonneg (s:=univ)
      (f:=fun q => rootEdge f q * rootEdge f q) (fun _ _ => mul_self_nonneg _)).mp a p (mem_univ _)
    exact mul_self_eq_zero.mp t
  funext z
  have u := sum_congr (s₁:=univ) rfl fun y _ => rootEdge.constant h z y
  rw [b,sum_const,card_univ,nsmul_eq_mul] at u
  exact (mul_eq_zero.mp u.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootEdge.path
#print axioms XuGap.MagneticGrid.Centered.rootEdge.constant
#print axioms XuGap.MagneticGrid.Centered.rootEnergy.nonneg
#print axioms XuGap.MagneticGrid.Centered.rootEnergy.comm
#print axioms XuGap.MagneticGrid.Centered.rootEnergy.zero

/-!
# An invertible periodic scalar equation on the full site space
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}

def rootLap (n : ℕ) [NeZero n] : (Site n → ℝ) →ₗ[ℝ] (Site n → ℝ) where
  toFun f x := rootEnergy (rootPoint x) f + ∑ z, f z
  map_add' a b := by
    ext x
    simp only [Pi.add_apply,rootEnergy,rootEdge,add_sub_add_comm,mul_add,sum_add_distrib]
    ring
  map_smul' c a := by
    ext x
    simp only [Pi.smul_apply,smul_eq_mul,rootEnergy,rootEdge,RingHom.id_apply,←mul_sub]
    rw [mul_add,Finset.mul_sum,Finset.mul_sum]
    exact congrArg (· + _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem rootLap.read (f g : Site n → ℝ) :
    ∑ x, g x * (rootLap n f x) =
    rootEnergy g f + (∑ x, g x)*(∑ x, f x) := by
  change (∑ x, g x * (rootEnergy (rootPoint x) f + ∑ z, f z)) = _
  simp only [mul_add,Finset.sum_add_distrib,rootEnergy,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  · refine sum_congr rfl fun p _ => ?_
    simp only [rootEdge,rootPoint,sub_sub_sub_cancel_right,← mul_assoc,← Finset.sum_mul]
    simp [mul_sub,sum_sub_distrib,mul_ite]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem rootLap.injective (n : ℕ) [NeZero n] : Function.Injective (rootLap n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  have e := rootLap.read f f
  rw [h] at e
  simp only [Pi.zero_apply,mul_zero,sum_const_zero] at e
  have v := rootEnergy.nonneg f
  have w : ∑ y, f y = 0 := by nlinarith
  exact rootEnergy.zero (by rw [w,zero_mul,add_zero] at e; exact e.symm) w

theorem rootLap.unique (u : ∀ g, rootEnergy g f = 0) (b : ∑ z, f z = 0) : f = 0 :=
  rootEnergy.zero (u f) b

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootLap.read
#print axioms XuGap.MagneticGrid.Centered.rootLap.injective
#print axioms XuGap.MagneticGrid.Centered.rootLap.unique
