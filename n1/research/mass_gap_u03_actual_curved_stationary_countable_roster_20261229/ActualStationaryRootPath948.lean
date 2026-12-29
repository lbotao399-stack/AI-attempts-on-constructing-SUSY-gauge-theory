import XuGap.ActualStationaryAxialEvaluation948

/-! Exact original reversal and root connector composition in the
same lifted edge-chain register. Root paths can be averaged only
with their true ordered endpoint geometry. -/
noncomputable section
namespace XuGap.ActualStationaryRootPath948
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryAxialChain948 XuGap.ActualStationaryAxialEvaluation948
open XuGap.ActualStationaryPathForceJets948
open XuGap.NativePTransitions947

def reversePath (p : List Step) := p.reverse.map opposite

theorem reverse_cons (s : Step) (p : List Step) : reversePath (s::p)=reversePath p++[opposite s] := by
  simp [reversePath,List.reverse_cons,List.map_append]

theorem disp_append (p q : List Step) : displacement stepVector (p++q)=
    displacement stepVector p+displacement stepVector q := by simp [displacement,List.map_append,List.sum_append]

theorem disp_reverse (p : List Step) : displacement stepVector (reversePath p)= -displacement stepVector p := by
  induction p with
  | nil=>simp [reversePath,displacement]
  | cons a p ih=>
    rw [reverse_cons,disp_append,ih]
    have h:=stepVector_opposite a
    simp only [displacement,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at *
    have e : stepVector (opposite a)= -stepVector a:=eq_neg_of_add_eq_zero_right h
    rw [e]
    abel

theorem path_reverse (x : Site) (p : List Step) :
    path (x+displacement stepVector p) (reversePath p)= -path x p := by
  induction p generalizing x with
  | nil=>simp [displacement,reversePath,path]
  | cons a p ih=>
    rw [reverse_cons,path_append,disp_reverse]
    have e : x+displacement stepVector (a::p) = (x+stepVector a)+displacement stepVector p := by
      simp [displacement,add_assoc]
    rw [e,ih]
    have h : x+stepVector a+displacement stepVector p + -displacement stepVector p=x+stepVector a := by abel
    rw [h]
    simp only [path,add_zero,edge_reverse]
    abel

theorem logs_append (A : LinkLog) (x : Site) (p q : List Step) :
    (actualLogs A x (p++q)).sum=(actualLogs A x p).sum+(actualLogs A (x+displacement stepVector p) q).sum := by
  rw [←eval_path,←eval_path,←eval_path,path_append,map_add]

theorem logs_reverse (A : LinkLog) (x : Site) (p : List Step) :
    (actualLogs A (x+displacement stepVector p) (reversePath p)).sum= -(actualLogs A x p).sum := by
  rw [←eval_path,←eval_path,path_reverse,map_neg]

/-- Two true paths from x,y to one endpoint give a root-to-site path
whose derivative is the difference of the original path derivatives. -/
theorem root_connector (A : LinkLog) (x y : Site) (p q : List Step)
    (h : x+displacement stepVector p=y+displacement stepVector q) :
    x+displacement stepVector (p++reversePath q)=y ∧
    (actualLogs A x (p++reversePath q)).sum=(actualLogs A x p).sum-(actualLogs A y q).sum := by
  constructor
  · rw [disp_append,disp_reverse,←add_assoc,h]
    abel
  · rw [logs_append,h,logs_reverse,sub_eq_add_neg]

end XuGap.ActualStationaryRootPath948
end

#print axioms XuGap.ActualStationaryRootPath948.path_reverse
#print axioms XuGap.ActualStationaryRootPath948.logs_reverse
#print axioms XuGap.ActualStationaryRootPath948.root_connector
