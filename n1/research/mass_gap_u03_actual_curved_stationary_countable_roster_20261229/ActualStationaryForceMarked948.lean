import XuGap.ActualStationaryQuaternionMean948

/-! Distinct marked tangent slots in the actual ordered link/frame word.
Exact degree-two pair-commutator polynomial with one independently
varying force slot; both orderings retained. -/
noncomputable section
namespace XuGap.ActualStationaryForceMarked948
open scoped Matrix
open XuGap.NativePTransitions947

abbrev Slot := Mat×Mat

def br (A B:Mat):Mat := A*B-B*A
def markSum (p:List Slot):Slot := ((p.map Prod.fst).sum,(p.map Prod.snd).sum)

def commJet (p:List Slot):Mat×Mat×Mat :=
  match p with
  | []=>(0,0,0)
  | a::q=>
    let v:=markSum q
    let c:=commJet q
    (br a.1 v.1+c.1,br a.2 v.1+br a.1 v.2+c.2.1,br a.2 v.2+c.2.2)

def commList : List Mat→Mat
  | []=>0
  | a::p=>br a p.sum+commList p

theorem markSum_eval (p:List Slot) (t:ℝ) :
    (p.map (fun a=>a.1+t • a.2)).sum=(markSum p).1+t • (markSum p).2 := by
  induction p with
  | nil=>simp [markSum]
  | cons a p ih=>simp only [List.map_cons,List.sum_cons,ih,markSum,smul_add]; abel

theorem br_eval (a b c d:Mat) (t:ℝ) :
    br (a+t • b) (c+t • d)=br a c+t • (br b c+br a d)+t^2 • br b d := by
  unfold br
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add,smul_smul,pow_two]
  abel

theorem commJet_eval (p:List Slot) (t:ℝ) :
    commList (p.map (fun a=>a.1+t • a.2))=
      (commJet p).1+t • (commJet p).2.1+t^2 • (commJet p).2.2 := by
  induction p with
  | nil=>simp [commList,commJet]
  | cons a p ih=>
    simp only [List.map_cons,commList,markSum_eval,br_eval,ih,commJet,smul_add]
    abel

end XuGap.ActualStationaryForceMarked948
end
#print axioms XuGap.ActualStationaryForceMarked948.markSum_eval
#print axioms XuGap.ActualStationaryForceMarked948.br_eval
#print axioms XuGap.ActualStationaryForceMarked948.commJet_eval
