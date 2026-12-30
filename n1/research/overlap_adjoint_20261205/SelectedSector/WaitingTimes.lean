import SelectedSector.QuadratureChain

/-! Each node leaves strictly positive heat on both sides of its
field. The two polynomial indices add nonnegative waiting times.
This is the order in Operators (26), from left to right. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S)

structure Node (ι : Type) where
  i : ι
  y : Spatial
  before : ℕ
  after : ℕ

def Node.op (h : ℕ) (a : Node ι) : H →L[ℂ] H :=
  euclideanStep S a.before * S.transport (spaceVector a.y)
    ((M a.i).matrix (originalWordHeatTime851 h)) * euclideanStep S a.after

def walk (h : ℕ) (u : H) : List (Node ι) → H
  | [] => u
  | a :: l => a.op M h (walk h u l)

def waits (j : ℕ) (i : ι) (p : FourMomentum) (f : Node ι → ℂ) : ℂ :=
  ∑ k ∈ ((laplace p.1).a j).support, (laplace p.1).a j k *
    ∑ r ∈ ((laplace (-p.1)).a j).support,
      (laplace (-p.1)).a j r * f ⟨i,p.2,k,r⟩

theorem waits.read (h j : ℕ) (i : ι) (p : FourMomentum) (v : H) (L : H →ₗ[ℂ] ℂ) :
    waits j i p (fun a => L (a.op M h v)) =
      L (laplaceTransport S p ((M i).matrix (originalWordHeatTime851 h)) j v) := by
  unfold waits laplaceTransport laplaceMove
  rw [(laplace_read S _).2,(laplace_read S _).2]
  simp only [Node.op,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def readChain (n j : ℕ) : List (Insert ι) → (List (Node ι) → ℂ) → ℂ
  | [], f => f []
  | a :: l, f => ∑ p ∈ (positionGrid n).range, cellWeight n p a.f *
      waits j a.i p (fun b => readChain n j l (fun v => f (b :: v)))

theorem readChain.value (h n j : ℕ) (u : H) (l : List (Insert ι)) (L : H →ₗ[ℂ] ℂ) :
    readChain n j l (fun v => L (walk M h u v)) = L (laplaceChain M h n j u l) := by
  induction l generalizing L with
  | nil => rfl
  | cons a l ih =>
    rw [readChain,laplaceChain,map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul,smul_eq_mul,← waits.read]
    have he (b : Node ι) : readChain n j l (fun v => L (walk M h u (b::v))) =
        L (b.op M h (laplaceChain M h n j u l)) :=
      ih (L.comp (b.op M h).toLinearMap)
    simp_rw [he]

#print axioms XuGap.SelectedSector.Node
#print axioms XuGap.SelectedSector.Node.op
#print axioms XuGap.SelectedSector.walk
#print axioms XuGap.SelectedSector.waits
#print axioms XuGap.SelectedSector.waits.read
#print axioms XuGap.SelectedSector.readChain
#print axioms XuGap.SelectedSector.readChain.value
end XuGap.SelectedSector
