import XuGap.ActualStationaryAxialChain948
import XuGap.ActualStationaryPathForceJets948
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Evaluate the actual free lifted edge chain in the literal Lie
log chart. Axial corner roster is geometric, one fixed list before
any actual field or differentiated coordinate direction. -/
noncomputable section
namespace XuGap.ActualStationaryAxialEvaluation948
open scoped Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryAxialChain948
open XuGap.ActualStationaryPathForceJets948

def evalChain (A : LinkLog) : Chain →ₗ[ℤ] Mat :=
  Finsupp.linearCombination ℤ (fun e : ActualStationaryAxialChain948.Link => A e.1 e.2)

theorem eval_edge (A : LinkLog) (x : Site) (s : Step) :
    evalChain A (ActualStationaryAxialChain948.edge x s)=signedLog A x s := by
  rcases s with ⟨i,b⟩
  cases b <;> simp [evalChain,ActualStationaryAxialChain948.edge,signedLog,Finsupp.linearCombination_single]

theorem eval_path (A : LinkLog) (x : Site) (p : List Step) :
    evalChain A (path x p)=(actualLogs A x p).sum := by
  induction p generalizing x with
  | nil=>simp [path,actualLogs,occurrences]
  | cons a p ih=>simp [path,actualLogs,occurrences,eval_edge,ih]

theorem corner_loop (x : Site) (a b : Step) :
    path x [a,b,opposite a,opposite b] = (Corner.mk x a b true).read := by
  have hxy : x+stepVector a+stepVector b=x+stepVector b+stepVector a := by abel
  have h0 : x+stepVector a+stepVector b+stepVector (opposite a)=x+stepVector b := by
    rw [hxy,add_assoc (x+stepVector b),stepVector_opposite,add_zero]
  simp only [path,Corner.read,if_true,h0]
  rw [hxy,edge_reverse,edge_reverse]
  abel

def loopLinear (A : LinkLog) (c : Corner) : Mat :=
  let W := (actualLogs A c.site [c.a,c.b,opposite c.a,opposite c.b]).sum
  if c.sign then W else -W

theorem eval_corner (A : LinkLog) (c : Corner) : evalChain A c.read=loopLinear A c := by
  rcases c with ⟨x,a,b,s⟩
  cases s
  · have h : (Corner.mk x a b false).read = - (Corner.mk x a b true).read := by rfl
    rw [h,map_neg,←corner_loop,eval_path]
    rfl
  · rw [←corner_loop,eval_path]
    rfl

theorem eval_roster (A : LinkLog) (p : List Corner) :
    evalChain A (CornerList.read p)=(p.map (loopLinear A)).sum := by
  induction p with
  | nil=>simp [CornerList.read]
  | cons c p ih=>simp [CornerList.read,eval_corner] at ih ⊢; rw [ih]

theorem actual_loop_deriv (A : LinkLog) (c : Corner) :
    HasDerivAt (fun t => if c.sign then pathTransport stepVector (edgeExp A t) c.site [c.a,c.b,opposite c.a,opposite c.b]
       else -(pathTransport stepVector (edgeExp A t) c.site [c.a,c.b,opposite c.a,opposite c.b])) (loopLinear A c) 0 := by
  rcases c with ⟨x,a,b,s⟩
  cases s
  · simpa [loopLinear] using (actual_first A x [a,b,opposite a,opposite b]).neg
  · simpa [loopLinear] using actual_first A x [a,b,opposite a,opposite b]

/-- Actual same lifted endpoints: one finite geometric list of true
plaquettes, valid for EVERY physical differentiated link direction.
The list length and anchor radius are polynomial in actual path
length. This pays axial gradient-removal geometry before source sums. -/
theorem exact_axial_roster (x : Site) (l r : List Step)
    (h : displacement stepVector l=displacement stepVector r) :
    ∃ p : List Corner, (∀ A : LinkLog,
      (actualLogs A x l).sum-(actualLogs A x r).sum=(p.map (loopLinear A)).sum) ∧
      p.length≤l.length^2+r.length^2 ∧ ∀ c∈p, reachable x c.site (max l.length r.length) := by
  obtain ⟨p,hp,hl,hs⟩:=same_endpoint_corners x l r h
  refine ⟨p,?_,hl,hs⟩
  intro A
  have e:=congrArg (evalChain A) hp
  rw [map_sub,eval_path,eval_path,eval_roster] at e
  exact e.symm

end XuGap.ActualStationaryAxialEvaluation948
end

#print axioms XuGap.ActualStationaryAxialEvaluation948.eval_path
#print axioms XuGap.ActualStationaryAxialEvaluation948.corner_loop
#print axioms XuGap.ActualStationaryAxialEvaluation948.actual_loop_deriv
#print axioms XuGap.ActualStationaryAxialEvaluation948.exact_axial_roster
