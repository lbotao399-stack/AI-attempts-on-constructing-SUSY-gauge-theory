import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact local angular-shell coefficient calculation before
continuum rotations, and the literal signed-permutation obstruction
to a scalar stress-tensor rotation number. No correlation limit
is inferred from these finite identities. -/
namespace ActualPreRotation
open Matrix
open scoped Matrix BigOperators
noncomputable section
abbrev Axis := Fin 4
abbrev Vec := Axis→ℝ
abbrev Tensor := Matrix Axis Axis ℝ

def outer (u v : Vec) : Tensor := fun i j=>u i*v j

def spinTest (X T : Tensor) : Tensor :=
  fun i j=> (∑ k, X i k*T k j)+(∑ k, X j k*T i k)

def angularTest (Y : Tensor) (x g : Vec) : Tensor := outer g (Y *ᵥ x)

theorem spinTest_outer (X : Tensor) (u v : Vec) :
    spinTest X (outer u v)=outer (X *ᵥ u) v+outer u (X *ᵥ v) := by
  ext i j
  simp only [spinTest,outer,Matrix.add_apply,Matrix.mulVec,dotProduct,
    Finset.sum_mul,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

/-- Product rule for the linear vector field: gradient of (Xx)·∇f
has Hessian term plus Xᵀ∇f. For skew X the relation is exactly
L_X∇f=∇L_Xf+X∇f. The source differentiability assumption is local
and provided by actual smooth separated shells. -/
theorem gradient_skew_identity (X H : Tensor) (x g : Vec)
    (hX : Xᵀ = -X) :
    H *ᵥ (X *ᵥ x) =
      (Xᵀ *ᵥ g+H *ᵥ (X *ᵥ x)) + X *ᵥ g := by
  rw [hX]
  ext i
  simp [Matrix.neg_mulVec] <;> ring

/-- Exact stress test coefficient of the nested angular commutator.
The source labels d=L_X∇f, h=∇L_Xf satisfy gradient_skew_identity.
The two terms are the actual bracket shell and the conserved shell
with test L_X f. No full rotation used. -/
theorem angular_commutator_coeff (X Y : Tensor) (x g d h : Vec)
    (hd : d=h+X *ᵥ g) :
    spinTest X (angularTest Y x g)-
        (outer d (Y *ᵥ x)+outer g (Y *ᵥ (X *ᵥ x))) =
      angularTest (X*Y-Y*X) x g-angularTest Y x h := by
  unfold angularTest
  rw [spinTest_outer,hd,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  ext i j
  simp only [outer,Matrix.add_apply,Matrix.sub_apply,Pi.add_apply,Pi.sub_apply]
  ring

/-- First and nested directional reads of a smooth test at a point;
g is its gradient and H its symmetric Hessian. -/
def vectorFieldRead (X : Tensor) (x g : Vec) : ℝ :=
  dotProduct g (X *ᵥ x)
def nestedVectorFieldRead (X Y H : Tensor) (x g : Vec) : ℝ :=
  dotProduct (X *ᵥ x) (Yᵀ *ᵥ g+H *ᵥ (Y *ᵥ x))

/-- Actual pullback orbital Lie sign. Symmetric Hessian terms cancel;
the finite test derivative bracket is -L_[X,Y], not +. -/
theorem orbital_lie_coeff (X Y H : Tensor) (x g : Vec)
    (hH : Hᵀ=H) :
    nestedVectorFieldRead X Y H x g-nestedVectorFieldRead Y X H x g =
      -vectorFieldRead (X*Y-Y*X) x g := by
  have hs : dotProduct (X *ᵥ x) (H *ᵥ (Y *ᵥ x)) =
      dotProduct (Y *ᵥ x) (H *ᵥ (X *ᵥ x)) := by
    calc
      _ = dotProduct (X *ᵥ x) (Hᵀ *ᵥ (Y *ᵥ x)) := by rw [hH]
      _ = _ := Matrix.dotProduct_transpose_mulVec H _ _
  unfold nestedVectorFieldRead vectorFieldRead
  rw [dotProduct_add,dotProduct_add,Matrix.dotProduct_transpose_mulVec,
    Matrix.dotProduct_transpose_mulVec,hs,Matrix.sub_mulVec,dotProduct_sub]
  simp only [Matrix.mulVec_mulVec]
  ring

/-- Sign change of a proper coordinate pair. -/
def flipTwo (a b i : Axis) : ℤ := if i=a∨i=b then -1 else 1
/-- Proper transposition compensated by a sign change on a third axis. -/
def flipOne (c i : Axis) : ℤ := if i=c then -1 else 1

def signFour (s : Axis→ℤ) (i j k l : Axis) : ℤ := s i*s j*s k*s l

def swapAxis (a b i : Axis) : Axis := Equiv.swap a b i

/-- The signed character argument in a purely finite certificate.
A proper even sign change or a compensated transposition reverses
every antisymmetric/symmetric pairing. The certificate is reduced by
kernel decide, not native_decide. -/
def numberCoverage (i j k l : Axis) : Prop :=
  i=j ∨
  (∃ a b : Axis, a≠b ∧ signFour (flipTwo a b) i j k l = -1) ∨
  (∃ a b c : Axis, a≠b ∧ c≠a ∧ c≠b ∧
    ((swapAxis a b k=k ∧ swapAxis a b l=l) ∨
     (swapAxis a b k=l ∧ swapAxis a b l=k)) ∧
    ((swapAxis a b i=i ∧ swapAxis a b j=j ∧
        signFour (flipOne c) i j k l=-1) ∨
     (swapAxis a b i=j ∧ swapAxis a b j=i ∧
        signFour (flipOne c) i j k l=1)))

instance (i j k l : Axis) : Decidable (numberCoverage i j k l) := by
  unfold numberCoverage
  infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem numberCoverage_all : ∀ i j k l : Axis, numberCoverage i j k l := by
  decide

/-- Actual local scalar number on the stress tensor vanishes solely
from antisymmetry of angular generator, symmetric stress tensor,
and the literal proper signed permutations. hflip and hswap are
exact covariance of actual local shell, not continuum rotations. -/
theorem no_stress_rotation_number (n : Axis→Axis→Axis→Axis→ℂ)
    (ha : ∀ i j k l,n j i k l= -n i j k l)
    (hs : ∀ i j k l,n i j l k=n i j k l)
    (hflip : ∀ a b : Axis, a≠b → ∀ i j k l,
      n i j k l=(signFour (flipTwo a b) i j k l:ℂ)*n i j k l)
    (hswap : ∀ a b c : Axis, a≠b → c≠a → c≠b → ∀ i j k l,
      n i j k l=(signFour (flipOne c) i j k l:ℂ)*
        n (swapAxis a b i) (swapAxis a b j) (swapAxis a b k) (swapAxis a b l)) :
    ∀ i j k l,n i j k l=0 := by
  intro i j k l
  rcases numberCoverage_all i j k l with he|⟨a,b,hab,hsg⟩|⟨a,b,c,hab,hca,hcb,hk,hi⟩
  · subst j
    exact CharZero.eq_neg_self_iff.mp (ha i i k l)
  · have hh := hflip a b hab i j k l
    rw [hsg] at hh
    norm_num at hh
    exact CharZero.eq_neg_self_iff.mp hh
  · have hh := hswap a b c hab hca hcb i j k l
    rcases hk with ⟨hk,hl⟩|⟨hk,hl⟩ <;>
      rcases hi with ⟨hi,hj,hsg⟩|⟨hi,hj,hsg⟩
    all_goals
      rw [hi,hj,hk,hl,hsg] at hh
      try rw [hs i j k l] at hh
      try rw [hs j i k l] at hh
      try rw [ha i j k l] at hh
      norm_num at hh
      exact CharZero.eq_neg_self_iff.mp hh

end
end ActualPreRotation
#print axioms ActualPreRotation.angular_commutator_coeff
#print axioms ActualPreRotation.numberCoverage_all
#print axioms ActualPreRotation.no_stress_rotation_number

#print axioms ActualPreRotation.orbital_lie_coeff
