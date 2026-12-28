import JetBounds

/-!
# The physical regulator and the fixed magnetic test use one spacing and one set of bare parameters
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}

open XuGap.ActualFiniteSU2OverlapU01 (FixedRegulator Geometry)

/-- Inputs at the physical periods. N is the common strictly increasing depth.
The UV scalar density at P is derived from the extensive scalar at A. -/
structure Boxes (S : MagneticScales) where
  i : ℕ
  side : S.n = 32*3^i*3^(periodIndex S.x i)
  spacing : S.a = ((32*3^i:ℕ):ℝ)⁻¹
  k : ℕ
  kpos : 0 < k
  N : ℕ → ℕ
  pos : ∀ j, 0 < N j
  deeper : StrictMono N
  β : ℕ → ℕ → ℝ
  nonneg : ∀ l j, 0 ≤ β l j
  wave : ∀ (_ : ℕ) (j : ℕ), Fin (N j) → ℝ
  positive : ∀ l j i, 0 < wave l j i
  u : ℕ → ℕ → ℝ

variable (A : Boxes S)

def Boxes.L (A : Boxes S) := 3^A.k
def Boxes.terminal (A : Boxes S) (l : ℕ) := 32*3^A.i*3^l
def Boxes.sideA (A : Boxes S) (l j : ℕ) := A.terminal l * A.L^(A.N j)
def Boxes.comp (A : Boxes S) (l j : ℕ) :=
  A.u l j * ((S.n:ℝ)/(A.terminal l:ℝ))^4

def Boxes.fixed (A : Boxes S) (l j : ℕ) : Micro S :=
  ⟨A.k,A.N j,A.kpos,A.pos j,A.β l j,A.nonneg l j,A.wave l j,A.positive l j,A.comp l j⟩

theorem terminal_positive (l : ℕ) : 0 < A.terminal l := by unfold Boxes.terminal; positivity

theorem side_numerical (l j : ℕ) :
    2 ≤ A.sideA l j ∧ Even (A.sideA l j) := by
  unfold Boxes.sideA Boxes.terminal Boxes.L
  constructor
  · apply le_trans (by decide : 2 ≤ 32)
    rw [mul_assoc,mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact (((by decide : Even 32).mul_right _).mul_right _).mul_right _

def Boxes.physical (A : Boxes S) (l j : ℕ) : FixedRegulator where
  geometry := ⟨A.sideA l j,(side_numerical A l j).1,(side_numerical A l j).2⟩
  spacing := S.a/(A.L:ℝ)^A.N j
  spacing_pos := by
    have a := S.ha
    have p : 0 < A.L := by unfold Boxes.L; positivity
    positivity
  beta := A.β l j
  beta_nonneg := A.nonneg l j

theorem shared_parameters (l j : ℕ) :
    (A.fixed l j).spacing = (A.physical l j).spacing ∧
    (A.fixed l j).β = (A.physical l j).beta ∧
    (A.fixed l j).running = (A.L:ℝ)^(3*A.N j) / ∏ i, A.wave l j i ∧
    (A.fixed l j).u = A.u l j * ((S.n:ℝ)/(A.terminal l:ℝ))^4 :=
  ⟨rfl,rfl,rfl,rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.terminal_positive
#print axioms XuGap.MagneticGrid.side_numerical
#print axioms XuGap.MagneticGrid.shared_parameters
