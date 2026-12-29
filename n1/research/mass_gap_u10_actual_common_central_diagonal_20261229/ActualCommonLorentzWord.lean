import XuGap.ActualGroundUnitaryExtensionUnitary
import XuGap.ContinuumSector
noncomputable section
open Set
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (R:LorentzAction S L)
  (a:L)
  (hAtom : ∀ A:ActualGroundAtom F,∃ q:List (ActualGroundAtom F)→₀ℂ,
    ∀ v:S.resolution.smooth,
    R.transform a (A.field.val.act v)=
      q.sum (fun l c=>c•actualGroundAtomAct l (R.transform a v)))

include hAtom in
theorem actualCommonLorentz_word (l:List (ActualGroundAtom F)):
    ∃ q:List (ActualGroundAtom F)→₀ℂ,
      ∀ v:S.resolution.smooth,
       R.transform a (actualGroundAtomAct l v)=
         q.sum (fun m c=>c•actualGroundAtomAct m (R.transform a v)):=by
  classical
  induction l with
  | nil=>
    refine ⟨Finsupp.single [] 1,?_⟩
    intro v
    simp [actualGroundAtomAct_nil,Finsupp.sum_single_index]
  | cons A l ih=>
    obtain ⟨p,hp⟩:=hAtom A
    obtain ⟨q,hq⟩:=ih
    let r : List (ActualGroundAtom F)→₀ℂ :=
      p.sum (fun m c=> q.sum (fun n d=> Finsupp.single (m++n) (c*d)))
    refine ⟨r,?_⟩
    intro v
    simp only [actualGroundAtomAct_cons,Module.End.mul_apply,hp,hq]
    simp only [Finsupp.sum, map_sum, map_smul,Finset.smul_sum,smul_smul]
    let B := Finsupp.linearCombination ℂ (fun m:List (ActualGroundAtom F)=>
      actualGroundAtomAct m (R.transform a v))
    change _=B r
    unfold r
    rw [Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finsupp.sum,map_sum]
    apply Finset.sum_congr rfl
    intro n _
    change _=(Finsupp.linearCombination ℂ _) (Finsupp.single (m++n) (p m*q n))
    rw [Finsupp.linearCombination_single,actualGroundAtomAct_append,Module.End.mul_apply]

#print axioms XuGap.actualCommonLorentz_word
end XuGap
