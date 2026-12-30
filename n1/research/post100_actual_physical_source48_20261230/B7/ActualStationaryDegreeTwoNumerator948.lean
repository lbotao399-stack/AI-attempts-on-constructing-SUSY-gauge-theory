import Mathlib.Data.Matrix.Block
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing
/-! Exact finite ordered Taylor coefficients of the actual stationary
compressed Gram, projected lower graph and inverse. There is no
analytic inverse at arbitrary field or assumption of a desired cap. -/
noncomputable section
open Matrix
open scoped Matrix
namespace LatticeGap.ActualStationaryDegreeTwoNumerator948

structure Jet (m n : Type*) where
  z0 : Matrix m n ℂ
  z1 : Matrix m n ℂ
  z2 : Matrix m n ℂ

def Jet.mul {m n p : Type*} [Fintype n] (A : Jet m n) (B : Jet n p) : Jet m p :=
  ⟨A.z0*B.z0, A.z0*B.z1+A.z1*B.z0,
    A.z0*B.z2+A.z1*B.z1+A.z2*B.z0⟩

def Jet.add {m n : Type*} (A B : Jet m n) : Jet m n :=
  ⟨A.z0+B.z0,A.z1+B.z1,A.z2+B.z2⟩
def Jet.adj {m n : Type*} (A : Jet m n) : Jet n m :=
  ⟨A.z0ᴴ,A.z1ᴴ,A.z2ᴴ⟩
def Jet.complement {m : Type*} [DecidableEq m] (A : Jet m m) : Jet m m :=
  ⟨1-A.z0,-A.z1,-A.z2⟩

variable {F G X : Type*} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X]

/-- Actual fixed target Gram. Fine graph B=1+projected G is already included
in the physical fine column SF. Real Taylor dagger is coefficient-wise. -/
def gram (SF : Jet X F) (AG : Jet X G) (P : Jet F F) (H : Jet G G) : Jet X X :=
  ((SF.mul P).mul SF.adj).add ((AG.mul H.complement).mul AG.adj)

omit [DecidableEq F] [Fintype X] [DecidableEq X] in
theorem gram_degree_zero (SF : Jet X F) (AG : Jet X G) (P : Jet F F) (H : Jet G G) :
    (gram SF AG P H).z0 = SF.z0*P.z0*SF.z0ᴴ+AG.z0*(1-H.z0)*AG.z0ᴴ := rfl

omit [DecidableEq F] [Fintype X] [DecidableEq X] in
theorem gram_degree_two (SF : Jet X F) (AG : Jet X G) (P : Jet F F) (H : Jet G G) :
    (gram SF AG P H).z2 =
      (SF.z0*P.z0)*SF.z2ᴴ +
      (SF.z0*P.z1+SF.z1*P.z0)*SF.z1ᴴ +
      (SF.z0*P.z2+SF.z1*P.z1+SF.z2*P.z0)*SF.z0ᴴ +
      ((AG.z0*(1-H.z0))*AG.z2ᴴ +
      (AG.z0*(-H.z1)+AG.z1*(1-H.z0))*AG.z1ᴴ +
      (AG.z0*(-H.z2)+AG.z1*(-H.z1)+AG.z2*(1-H.z0))*AG.z0ᴴ) := rfl

def projectedGraph (P G0 : Jet F F) : Jet F F :=
  (P.complement.mul G0).mul P

theorem lower_graph_degree_one (P G0 : Jet F F) (h : G0.z0=0) :
    (projectedGraph P G0).z1=(1-P.z0)*G0.z1*P.z0 := by
  simp [projectedGraph,Jet.mul,Jet.complement,h]

theorem lower_graph_degree_two (P G0 : Jet F F) (h : G0.z0=0) :
    (projectedGraph P G0).z2 =
      (1-P.z0)*G0.z2*P.z0-P.z1*G0.z1*P.z0+(1-P.z0)*G0.z1*P.z1 := by
  simp [projectedGraph,Jet.mul,Jet.complement,h]
  noncomm_ring

def inverseJet (Z : Jet X X) (Q : Matrix X X ℂ) : Jet X X :=
  ⟨Q, -(Q*Z.z1*Q), Q*Z.z1*Q*Z.z1*Q-Q*Z.z2*Q⟩

theorem inverse_left_one (Z : Jet X X) (Q : Matrix X X ℂ) (h:Z.z0*Q=1) :
    (Z.mul (inverseJet Z Q)).z1=0 := by
  change Z.z0*(-(Q*Z.z1*Q))+Z.z1*Q=0
  calc
    _= -(Z.z0*Q)*Z.z1*Q+Z.z1*Q := by noncomm_ring
    _=0 := by rw [h]; simp

theorem inverse_left_two (Z : Jet X X) (Q : Matrix X X ℂ) (h:Z.z0*Q=1) :
    (Z.mul (inverseJet Z Q)).z2=0 := by
  change Z.z0*(Q*Z.z1*Q*Z.z1*Q-Q*Z.z2*Q)+Z.z1*(-(Q*Z.z1*Q))+Z.z2*Q=0
  calc
    _=(Z.z0*Q)*Z.z1*Q*Z.z1*Q-(Z.z0*Q)*Z.z2*Q-Z.z1*Q*Z.z1*Q+Z.z2*Q := by noncomm_ring
    _=0 := by rw [h]; noncomm_ring

theorem inverse_right_one (Z : Jet X X) (Q : Matrix X X ℂ) (h:Q*Z.z0=1) :
    ((inverseJet Z Q).mul Z).z1=0 := by
  change Q*Z.z1+(-(Q*Z.z1*Q))*Z.z0=0
  calc
    _= Q*Z.z1-Q*Z.z1*(Q*Z.z0) := by noncomm_ring
    _=0 := by rw [h]; simp

theorem inverse_right_two (Z : Jet X X) (Q : Matrix X X ℂ) (h:Q*Z.z0=1) :
    ((inverseJet Z Q).mul Z).z2=0 := by
  change Q*Z.z2+(-(Q*Z.z1*Q))*Z.z1+(Q*Z.z1*Q*Z.z1*Q-Q*Z.z2*Q)*Z.z0=0
  calc
    _=Q*Z.z2-Q*Z.z1*Q*Z.z1+Q*Z.z1*Q*Z.z1*(Q*Z.z0)-Q*Z.z2*(Q*Z.z0) := by noncomm_ring
    _=0 := by rw [h]; noncomm_ring

#print axioms gram_degree_zero
#print axioms gram_degree_two
#print axioms lower_graph_degree_one
#print axioms lower_graph_degree_two
#print axioms inverse_left_one
#print axioms inverse_left_two
#print axioms inverse_right_one
#print axioms inverse_right_two
end LatticeGap.ActualStationaryDegreeTwoNumerator948
end
