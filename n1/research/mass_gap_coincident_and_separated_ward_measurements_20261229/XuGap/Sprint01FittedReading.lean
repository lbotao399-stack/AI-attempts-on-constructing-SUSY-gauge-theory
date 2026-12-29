import XuGap.Sprint01FirstRow

/-!
# Fixed physical reading of the five-coordinate discrepancy

A panel is a finite sum. Its coefficients may include the common
normalization, spin, color, clover and test factors. Nothing in the
mass derivative differentiates either of the two fitting maps.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset
open XuGap.ActualFiniteSU2OverlapU01

structure Panel (r : XuGap.ActualU1FiniteRegulator) (I J : Type) where
  one : I → FirstRow r
  two : J → Source r
  finiteOne : ∀ i, (one i).FiniteReads
  finiteTwo : ∀ j, (two j).FiniteReads
  flow : ∀ j, ∃ (ν : Fin 4) (v : ℝ → SU2), (two j).Flow ν v

variable {r : XuGap.ActualU1FiniteRegulator} {I J : Type} [Fintype I] [Fintype J]

namespace Panel
variable (p : Panel r I J)

def c := ∑ i, FirstRow.read (r := r) (p.one i).chi
def e₁ := ∑ i, FirstRow.read (r := r) (p.one i).marked
def far₁ := ∑ i, FirstRow.read (r := r) (p.one i).far
def e₂ := ∑ j, ((p.two j).read true).active
def opposite := ∑ j, ((p.two j).read false).opposite
def far₂ := ∑ j, (((p.two j).read false).S - ((p.two j).read true).S)

omit [Fintype J] in
theorem first : p.e₁ = -2*p.c + p.far₁ := by
  unfold e₁ c far₁
  simp_rw [fun i => (p.one i).integrated (p.finiteOne i)]
  rw [sum_add_distrib, ← Finset.mul_sum]

omit [Fintype I] in
theorem second : p.e₂ = p.opposite + p.far₂ := by
  unfold e₂ opposite far₂
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  obtain ⟨ν,v,h⟩ := p.flow j
  exact ((p.two j).originalBalance h (p.finiteTwo j)).1

end Panel

/-- These three equalities specify which bare observables the linear
read M evaluates. They are registration data, separate from the Ward
equations and from bounds on the discrepancy. -/
structure Fitted (r : XuGap.ActualU1FiniteRegulator) (I J V : Type)
    [Fintype I] [Fintype J] [AddCommGroup V] [Module ℂ V] where
  panel : Panel r I J
  current : Stencil r.geometry.n
  W : V →ₗ[ℂ] Five
  D : Five →ₗ[ℂ] V
  M : V →ₗ[ℂ] ℂ
  E₁ : V
  E₂ : V
  k₁ : ℂ
  k₂ : ℂ
  bare : ∀ w, M (D w) = current.bare w
  first : M E₁ = panel.e₁
  second : M E₂ = panel.e₂

variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Fitted
variable (p : Fitted r I J V)

def label := p.k₁ • p.E₁ + p.k₂ • p.E₂
def read := p.W p.label
def branch := p.current.toBranch p.read p.k₁ p.k₂ p.panel.c p.panel.far₁
def gap := p.M (delta p.W p.D p.label)

theorem exactGap :
    p.gap = p.branch.discrepancy (-2*p.panel.c+p.panel.far₁)
      (p.panel.opposite + p.panel.far₂) := by
  rw [← p.panel.first, ← p.panel.second, ← p.first, ← p.second]
  exact p.current.measuredDelta p.W p.D p.M p.bare p.E₁ p.E₂ p.k₁ p.k₂ p.panel.c p.panel.far₁

def remainder (A : ℂ) :=
  p.branch.defect A p.panel.opposite p.panel.far₂ p.gap

/-- The identity before any division, valid even for a degenerate direction. -/
theorem undivided (A : ℂ) :
    let b := p.branch
    b.u₁ * (b.ds + A*b.dt + 2*b.c) =
      2*(b.u₁-b.k₁)*b.c + b.k₁*b.far₁ + b.k₂*(p.panel.opposite+p.panel.far₂) -
      p.gap - b.prof - b.x₃*b.third + (b.u₁*A-b.u₂)*b.dt := by
  rw [p.exactGap]
  dsimp only [Branch.discrepancy, branch, Stencil.toBranch]
  ring

theorem shiftedReading (A : ℂ) (hu : p.branch.u₁ ≠ 0) :
    p.branch.ds + A*p.branch.dt + 2*p.branch.c = p.remainder A := by
  rw [remainder, Branch.defect, eq_div_iff hu, mul_comm]
  exact p.undivided A

end Fitted
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.Panel
#print axioms XuGap.Sprint01.Panel.c
#print axioms XuGap.Sprint01.Panel.e₁
#print axioms XuGap.Sprint01.Panel.far₁
#print axioms XuGap.Sprint01.Panel.e₂
#print axioms XuGap.Sprint01.Panel.opposite
#print axioms XuGap.Sprint01.Panel.far₂
#print axioms XuGap.Sprint01.Panel.first
#print axioms XuGap.Sprint01.Panel.second
#print axioms XuGap.Sprint01.Fitted
#print axioms XuGap.Sprint01.Fitted.label
#print axioms XuGap.Sprint01.Fitted.read
#print axioms XuGap.Sprint01.Fitted.branch
#print axioms XuGap.Sprint01.Fitted.gap
#print axioms XuGap.Sprint01.Fitted.exactGap
#print axioms XuGap.Sprint01.Fitted.remainder
#print axioms XuGap.Sprint01.Fitted.undivided
#print axioms XuGap.Sprint01.Fitted.shiftedReading
