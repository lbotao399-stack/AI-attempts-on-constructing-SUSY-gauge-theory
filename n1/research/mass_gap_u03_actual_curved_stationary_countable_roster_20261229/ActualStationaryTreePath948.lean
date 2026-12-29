import XuGap.ActualStationaryRootPath948

/-! Tree-slice actual local route identity. Two original tree paths
have zero evaluated link sum; the joined root-to-root path reads
exactly the one actual non-tree edge. No gauge-unfixed inverse. -/
noncomputable section
namespace XuGap.ActualStationaryTreePath948
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948 XuGap.ActualStationaryRootPath948
open XuGap.ActualStationaryAxialChain948 XuGap.ActualStationaryAxialEvaluation948
open XuGap.NativePTransitions947

def route (p q : List Step) (a : Step) := p++[a]++reversePath q

theorem route_endpoint (x y e : Site) (p q : List Step) (a : Step)
    (hp : x+displacement stepVector p=e) (hq : y+displacement stepVector q=e+stepVector a) :
    x+displacement stepVector (route p q a)=y := by
  unfold route
  rw [disp_append,disp_append,disp_reverse,←add_assoc,←add_assoc,hp]
  have he : displacement stepVector [a]=stepVector a := by simp [displacement]
  rw [he,←hq]
  abel

theorem tree_edge_read (A : LinkLog) (x y e : Site) (p q : List Step) (a : Step)
    (hp : x+displacement stepVector p=e) (hq : y+displacement stepVector q=e+stepVector a)
    (ht : (actualLogs A x p).sum=0) (hs : (actualLogs A y q).sum=0) :
    (actualLogs A x (route p q a)).sum=signedLog A e a := by
  unfold route
  have he : x+displacement stepVector (p++[a])=e+stepVector a := by
    rw [disp_append,←add_assoc,hp]
    simp [displacement]
  rw [logs_append,logs_append,hp,ht,zero_add,he,←hq,logs_reverse,hs,neg_zero,add_zero]
  simp [actualLogs,occurrences]

/-- One original predictor row as normalized weighted true root-to-root
paths, with actual lifted endpoints; an internal edge uses empty path. -/
structure PredRow (K : Type*) [Fintype K] (x y : Site) where
  path : K→List Step
  endpoint : ∀ k,x+displacement stepVector (path k)=y
  weight : K→ℝ
  norm : ∑ k,weight k=1
  positive : ∀ k,0≤weight k

def PredRow.read {K : Type*} [Fintype K] {x y : Site} (R : PredRow K x y) (A : LinkLog) : Mat :=
  ∑ k,R.weight k • (actualLogs A x (R.path k)).sum

/-- The exact axial correction roster of the original tree route
minus each original predictor path, selected before A. -/
theorem tree_pred_roster {K : Type*} [Fintype K] {x y e : Site} (R : PredRow K x y)
    (p q : List Step) (a : Step) (hp : x+displacement stepVector p=e)
    (hq : y+displacement stepVector q=e+stepVector a) :
    ∃ c : K→List Corner,
      (∀ A : LinkLog, (actualLogs A x p).sum=0 → (actualLogs A y q).sum=0 →
        signedLog A e a-R.read A = ∑ k,R.weight k • ((c k).map (loopLinear A)).sum) ∧
      (∀ k,(c k).length≤(route p q a).length^2+(R.path k).length^2) ∧
      (∀ k u,u ∈ c k → reachable x u.site (max (route p q a).length (R.path k).length)) := by
  have he (k:K) : displacement stepVector (route p q a)=displacement stepVector (R.path k) :=
    add_left_cancel ((route_endpoint x y e p q a hp hq).trans (R.endpoint k).symm)
  choose c ha hl hs using fun k => exact_axial_roster x (route p q a) (R.path k) (he k)
  refine ⟨c,?_,hl,hs⟩
  intro A ht hu
  have h (k:K) := ha k A
  rw [tree_edge_read A x y e p q a hp hq ht hu] at h
  simp_rw [←h]
  simp_rw [smul_sub,Finset.sum_sub_distrib]
  rw [PredRow.read,←Finset.sum_smul,R.norm,one_smul]

end XuGap.ActualStationaryTreePath948
end

#print axioms XuGap.ActualStationaryTreePath948.route_endpoint
#print axioms XuGap.ActualStationaryTreePath948.tree_edge_read
#print axioms XuGap.ActualStationaryTreePath948.tree_pred_roster
