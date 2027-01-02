import ActualNativeStrengthenedJetComposition432
import ActualNativePhysicalRateComposition432
import ActualNativePhysicalCompressionProductJet432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {m0:ℕ}[NeZero m0]{I J K Read:Type}
variable {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    {f:I→NativeSite m0}{g:J→NativeSite m0}{h:K→NativeSite m0}{s:Read→NativeSite m0}{a:ℝ}
/-- Positive common price on the same original occurrence and exact
physical reach length, with only its weight strengthened. -/
def ActualNativePhysicalStrongJetBudget432
    (u:ActualNativePhysicalPathReach432 A f g s a)(P:ActualNativeCommonPathJetEnvelope432 A)(ν:ℝ)(b:ActualNativeJetTriple432):Prop:=
  ActualNativePathJetBudgetTriple432 (actualNativePhysicalStrongWeight432 u ν)
    (actualNativeStrengthenedCommonEnvelope432 A P (fun i j p=>(u.len i j p:ℝ)) ν) b
namespace ActualNativePhysicalStrongJetBudget432
theorem mul (u:ActualNativePhysicalPathReach432 A f g s a)(v:ActualNativePhysicalPathReach432 B g h s a)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 B)(ν:ℝ)(b c:ActualNativeJetTriple432)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν b)(hv:ActualNativePhysicalStrongJetBudget432 v Q ν c):
    ActualNativePhysicalStrongJetBudget432 (u.mul v) (actualNativePathCommonJetMul432 A B P Q) ν (b.mul c):=by
  unfold ActualNativePhysicalStrongJetBudget432 actualNativePhysicalStrongWeight432
  rw [show (fun i j p=>((u.mul v).len i j p:ℝ))=(fun i j p=>
    (u.len i p.1 p.2.1:ℝ)+(v.len p.1 j p.2.2:ℝ)) by
      funext i j p
      change ((u.len i p.1 p.2.1+v.len p.1 j p.2.2:ℕ):ℝ)=_
      exact Nat.cast_add _ _]
  exact actualNativeStrengthenedJetMul432 A B P Q _ _ ν b c hu hv
theorem add {D:ActualCountableColorPath I J Read}(u:ActualNativePhysicalPathReach432 A f g s a)(v:ActualNativePhysicalPathReach432 D f g s a)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 D)(ν:ℝ)(b c:ActualNativeJetTriple432)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν b)(hv:ActualNativePhysicalStrongJetBudget432 v Q ν c):
    ActualNativePhysicalStrongJetBudget432 (u.add v) (actualNativePathCommonJetAdd432 A D P Q) ν (b.add c):=by
  unfold ActualNativePhysicalStrongJetBudget432 actualNativePhysicalStrongWeight432
  rw [show (fun i j p=>((u.add v).len i j p:ℝ))=(fun i j p=>Sum.elim
    (fun q=>(u.len i j q:ℝ)) (fun q=>(v.len i j q:ℝ)) p) by funext i j p;cases p <;> rfl]
  exact actualNativeStrengthenedJetAdd432 A D P Q _ _ ν b c hu hv
theorem adj (u:ActualNativePhysicalPathReach432 A f g s a)(P:ActualNativeCommonPathJetEnvelope432 A)(ν:ℝ)(b:ActualNativeJetTriple432)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν b):
    ActualNativePhysicalStrongJetBudget432 u.adj (actualNativePathCommonJetAdj432 A P) ν b:=
  actualNativeStrengthenedJetAdj432 A P _ ν b hu
theorem scale (u:ActualNativePhysicalPathReach432 A f g s a)(P:ActualNativeCommonPathJetEnvelope432 A)(ν:ℝ)(b:ActualNativeJetTriple432)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν b)(z:ℂ):
    ActualNativePhysicalStrongJetBudget432 (u.scale z) (actualNativePathCommonJetScale432 A P z) ν (b.scale z):=
  actualNativeStrengthenedJetScale432 A P _ ν b z hu
theorem one [DecidableEq I](f:I→NativeSite m0)(s:Read→NativeSite m0)(a ν:ℝ):
    ActualNativePhysicalStrongJetBudget432 (ActualNativePhysicalPathReach432.one f s a)
      (actualNativePathOneEnvelope432 (I:=I) (Read:=Read)) ν ActualNativeJetTriple432.one:=by
  let u:=ActualNativePhysicalPathReach432.one f s a
  have h:=ActualNativePathJetBudgetTriple432.one (I:=I) (Read:=Read)
  unfold ActualNativePhysicalStrongJetBudget432
  constructor
  · convert h.value using 1
    unfold actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432
    congr 1
    funext i j p
    simp [u,ActualNativePhysicalPathReach432.one]
  · convert h.first using 1
    unfold actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432
    congr 1
    funext i j p
    simp [u,ActualNativePhysicalPathReach432.one]
  · convert h.second using 1
    unfold actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432
    congr 1
    funext i j p
    simp [u,ActualNativePhysicalPathReach432.one]
end ActualNativePhysicalStrongJetBudget432

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.mul
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.add
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.adj
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.scale
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.one
