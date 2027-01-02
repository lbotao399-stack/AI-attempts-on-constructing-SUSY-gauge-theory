import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import n1.research.u07_literal_observer_mass_20270102.PathMass
import n1.research.u07_literal_observer_mass_20270102.ChargedPair
import n1.research.u07_literal_observer_mass_20270102.NativeTransport

/-! Exact source bindings to the literal finite actual U01 definitions
from the pinned 4.32 native source closure. This is not the full
selected source/history construction. -/

noncomputable section
open scoped Matrix BigOperators
namespace U07NativeBinding
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01

variable (n L : ℕ) [NeZero (n*L)]

def actualChild (c : U07LiteralObserver.Fine n L) :
    Site n × Site L ≃ Site (n*L) :=
  U07LiteralObserver.nativeChild n L c

theorem actual_child_coordinates (c : U07LiteralObserver.Fine n L)
    (r : Site n) (d : Site L) (i : Fin 4) :
    ZMod.finEquiv (n*L) (coord (actualChild n L c (r,d)) i) =
      ((coord d i).val + L*(coord r i).val : ℕ) + c i :=
  U07LiteralObserver.native_endpoint_formula n L c r d i

/-! Actual native stepWeight has exactly the historical
Site n × (tail × digit) labels, but the child equiv is built above. -/
section ActualWeights
variable {Tail : Type*} [Fintype Tail] [Nonempty Tail]

def actualStepWeight (tail : Tail → U07LiteralObserver.Fine n L)
    (r : Site n) (a : Site (n*L) × (Tail × Site L)) : ℝ :=
  if a.1 = actualChild n L (tail a.2.1) (r,a.2.2) then
    (Fintype.card Tail:ℝ)⁻¹ / (L:ℝ)^4 else 0

theorem actual_weight_row (tail : Tail → U07LiteralObserver.Fine n L) (r : Site n) :
    (∑ a, actualStepWeight n L tail r a) = 1 := by
  classical
  let w : Tail → ℝ := fun _ => (Fintype.card Tail:ℝ)⁻¹
  have hw : (∑ q, w q) = 1 := by simp [w]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [actualStepWeight,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Fintype.sum_prod_type,←hw]
  apply Finset.sum_congr rfl
  intro q hq
  have hc : Fintype.card (Site L) = L^4 := by
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    ring
  dsimp only [w]
  rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_pow]
  have hn : (L:ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 from fun h => NeZero.ne (n*L) (by simp [h]))
  field_simp

theorem actual_weight_column (tail : Tail → U07LiteralObserver.Fine n L) (z : Site (n*L)) :
    (L:ℝ)^4 * (∑ r, ∑ a, actualStepWeight n L tail r (z,a)) = 1 := by
  classical
  let w : Tail → ℝ := fun _ => (Fintype.card Tail:ℝ)⁻¹
  have hw : (∑ q, w q) = 1 := by simp [w]
  simp_rw [Fintype.sum_prod_type (fun a : Tail × Site L => actualStepWeight n L tail _ (z,a))]
  rw [Finset.sum_comm,Finset.mul_sum,←hw]
  apply Finset.sum_congr rfl
  intro q hq
  have he : (∑ r, ∑ d, actualStepWeight n L tail r (z,(q,d))) =
      ∑ y : Site (n*L), if z=y then w q/(L:ℝ)^4 else 0 := by
    rw [← Fintype.sum_prod_type',← (actualChild n L (tail q)).sum_comp]
    rfl
  rw [he,Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
  have hn : (L:ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 from fun h => NeZero.ne (n*L) (by simp [h]))
  field_simp
end ActualWeights

#print axioms U07NativeBinding.actual_weight_row
#print axioms U07NativeBinding.actual_weight_column

def adjReal (u : SU2) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => adjColor u i j

theorem adjReal_left_orthogonal (u : SU2) : (adjReal u)ᵀ*adjReal u=1 := by
  have hm : ((adjReal u)ᵀ*adjReal u).map Complex.ofRealHom = (1:Mat3) := by
    rw [Matrix.map_mul]
    have hs : ((adjReal u)ᵀ).map Complex.ofRealHom = star (adMatrix u) := by
      ext i j
      simp [adjReal,adMatrix,Matrix.star_apply]
    rw [hs,show (adjReal u).map Complex.ofRealHom=adMatrix u from rfl,
      adjoint_unitaryL]
  ext i j
  have h := congrArg (fun M : Mat3 => (M i j).re) hm
  by_cases hij : i=j <;> simpa [Matrix.one_apply,hij] using h

theorem adjReal_right_orthogonal (u : SU2) : adjReal u*(adjReal u)ᵀ=1 := by
  have hm : (adjReal u*(adjReal u)ᵀ).map Complex.ofRealHom = (1:Mat3) := by
    rw [Matrix.map_mul]
    have hs : ((adjReal u)ᵀ).map Complex.ofRealHom = star (adMatrix u) := by
      ext i j
      simp [adjReal,adMatrix,Matrix.star_apply]
    rw [hs,show (adjReal u).map Complex.ofRealHom=adMatrix u from rfl,
      adjoint_unitaryR]
  ext i j
  have h := congrArg (fun M : Mat3 => (M i j).re) hm
  by_cases hij : i=j <;> simpa [Matrix.one_apply,hij] using h

theorem actual_signed_pair {A : Type*} [Ring A] [Algebra ℝ A]
    (u : SU2) (σ : ℝ) (x y : Fin 3 → A) :
    σ • U07ChargedPair.pair
      (U07ChargedPair.rotate (adjReal u)ᵀ x)
      (U07ChargedPair.rotate (adjReal u)ᵀ y) =
      σ • U07ChargedPair.pair x y := by
  apply U07ChargedPair.signed_pair_rotation
  rw [Matrix.transpose_transpose,adjReal_right_orthogonal]

variable {n}
def realSeam (x : Site n) (μ : Fin 4) : ℝ :=
  if (coord x μ).val+1=n then -1 else 1

theorem realSeam_sq (x : Site n) (μ : Fin 4) :
    realSeam x μ * realSeam x μ = 1 := by
  unfold realSeam
  split <;> norm_num

theorem realSeam_eq (x : Site n) (μ : Fin 4) :
    (realSeam x μ : ℂ) = spinSeam x μ := by
  unfold realSeam spinSeam
  split <;> simp_all

def actualForward (U : Config n) (x : Site n) (μ : Fin 4) :=
  U07NativeTransport.signedSpinColor (realSeam x μ) (adjReal (U (x,μ)))

theorem actual_forward_unitary (U : Config n) (x : Site n) (μ : Fin 4) :
    (actualForward U x μ)ᴴ * actualForward U x μ = 1 :=
  U07NativeTransport.signed_spin_color_unitary _ (adjReal_left_orthogonal _)
    _ (realSeam_sq _ _)

theorem actual_forward_entry [NeZero n] (U : Config n) (x : Site n)
    (μ : Fin 4) (a b : Fin 3) (s t : Fin 4) :
    actualForward U x μ (a,s) (b,t) =
      shift U μ (x,s,a) (advance x μ,t,b) := by
  simp only [actualForward,U07NativeTransport.signedSpinColor,
    Matrix.blockDiagonal_apply,U07NativeTransport.seamColor,
    U07NativeTransport.color,Matrix.smul_apply,Matrix.map_apply,
    smul_eq_mul,realSeam_eq,adjReal,shift]
  by_cases h : s=t <;> simp [h]

theorem actual_backward_entry [NeZero n] (U : Config n) (x : Site n)
    (μ : Fin 4) (a b : Fin 3) (s t : Fin 4) :
    (actualForward U x μ)ᴴ (a,s) (b,t) =
      star (shift U μ) (advance x μ,s,a) (x,t,b) := by
  simp only [Matrix.conjTranspose_apply,Matrix.star_apply]
  rw [actual_forward_entry U x μ b a t s]

#print axioms U07NativeBinding.actual_backward_entry

theorem actual_backward_unitary (U : Config n) (x : Site n) (μ : Fin 4) :
    ((actualForward U x μ)ᴴ)ᴴ * (actualForward U x μ)ᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp (actual_forward_unitary U x μ)

/-- A path term carries its literal positive-link site and axis;
false orientation reads the inverse (adjoint) transport at that
positive-link site. The list is in the original transport-product
order, not reordered by a matrix norm argument. -/
abbrev PathStep (n : ℕ) := Site n × Fin 4 × Bool

def actualStep (U : Config n) (e : PathStep n) : U07NativeTransport.C12 :=
  if e.2.2 then actualForward U e.1 e.2.1 else (actualForward U e.1 e.2.1)ᴴ

theorem actual_step_unitary (U : Config n) (e : PathStep n) :
    (actualStep U e)ᴴ*actualStep U e=1 := by
  unfold actualStep
  split
  · exact actual_forward_unitary U _ _
  · exact actual_backward_unitary U _ _

def actualPath (U : Config n) (steps : List (PathStep n)) :
    U07NativeTransport.C12 := (steps.map (actualStep U)).prod

theorem actual_path_unitary (U : Config n) (steps : List (PathStep n)) :
    (actualPath U steps)ᴴ * actualPath U steps = 1 := by
  apply U07NativeTransport.path_product_unitary
  intro A hA
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hA
  exact actual_step_unitary U e

#print axioms U07NativeBinding.actual_backward_unitary
#print axioms U07NativeBinding.actual_step_unitary
#print axioms U07NativeBinding.actual_path_unitary
#print axioms U07NativeBinding.actual_child_coordinates
#print axioms U07NativeBinding.adjReal_left_orthogonal
#print axioms U07NativeBinding.adjReal_right_orthogonal
#print axioms U07NativeBinding.actual_signed_pair
#print axioms U07NativeBinding.realSeam_sq
#print axioms U07NativeBinding.realSeam_eq
#print axioms U07NativeBinding.actual_forward_unitary
#print axioms U07NativeBinding.actual_forward_entry
end U07NativeBinding
