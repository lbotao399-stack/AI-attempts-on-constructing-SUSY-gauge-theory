import XuGap.SpinSteps

/-!
# Tested infinitesimal actions of the three spin paths
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {m n : ℕ} {u d a : WeylPair}

structure TensorRate (L : SpinPath) where
  gen : ∀ m n, Module.End ℂ (BiSpin m n)
  component : ∀ m n u d i,
    gen m n (spinPairPower m n u d) i =
      spinDifferential m u (L.vel u) i.1 * spinPower n d i.2

def raisingRate : TensorRate raisePath where
  gen := slotRaise
  component m n u d i := by
    rw [spinDifferential_raise,mul_assoc]
    rfl

def loweringRate : TensorRate lowerPath where
  gen := slotLower
  component m n u d i := by
    rw [spinDifferential_lower,mul_assoc]
    rfl

def diagonalRate : TensorRate cartanPath where
  gen := slotCartan
  component m n u d i := by
    rw [spinDifferential_cartan,mul_assoc]
    rfl

theorem LeftSlope.vector {κ : Type} [Fintype κ] {x : ℂ → κ → ℂ} {y : κ → ℂ}
    (h : ∀ j, LeftSlope (fun z => x z j) (y j)) (f : (κ → ℂ) →ₗ[ℂ] ℂ) :
    LeftSlope (fun z => f (x z)) (f y) := by
  let b := Pi.basisFun ℂ κ
  have e (v : κ → ℂ) : f v = ∑ i, f (b i) * v i := by
    have k := congrArg f (b.sum_repr v)
    rw [map_sum] at k
    refine k.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  rw [e y,show (fun z => f (x z)) = (fun z => ∑ i, f (b i) * x z i) from funext fun z => e _]
  exact LeftSlope.sum _ (F := fun i z => f (b i) * x z i) (fun i => (h i).scalar _)

theorem TensorRate.tested {L : SpinPath} (A : TensorRate L) (u d : WeylPair)
    (f : BiSpin m n →ₗ[ℂ] ℂ) :
    LeftSlope (fun z => f (spinPairPower m n (L.mat z u) (dottedMap (L.mat z) d)))
      (f (A.gen m n (spinPairPower m n u d))) := by
  apply LeftSlope.vector _ f
  intro i
  rw [A.component]
  exact L.paired u d i

#print axioms XuGap.LeftSlope.vector
#print axioms XuGap.TensorRate.tested

end XuGap
