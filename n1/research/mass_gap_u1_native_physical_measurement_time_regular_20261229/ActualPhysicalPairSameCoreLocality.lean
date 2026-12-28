import XuGap.ActualNativeRawShift
import XuGap.ActualScaledShiftRowsLocality
import XuGap.ActualRawEq13RowRules
import XuGap.ActualNativeSpinVariation
import XuGap.ActualSameCoreWard

noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
  (U : Ultrafilter ℕ) (e : ℕ → ℝ) (hp : ∀ n,0<e n)
variable (i : ι) (f g : SpaceTest) (a : ℕ→ℂ) (r:ℝ)
  (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (hg:HasCompactSupport (⇑g:Momentum→ℂ))
  (hRf:tsupport f⊆closedBall 0 r) (hRg:tsupport g⊆closedBall 0 r)
  (w : WardLocality X.fields)
variable (LL : OriginalLocalPair S e (fun n=>(hp n).le))

include hf hg hRf hRg w in
set_option maxHeartbeats 3000000 in
theorem actualPhysicalPair_sameCoreLocality
    (hLF : LL.F=actualScaledReadF X e i f a)
    (hLG : LL.G=actualScaledReadG X e i g a) :
    let T := actualJointSpectrum U S e (fun n=>(hp n).le) hp
    ActualSameCoreLocality T (actualNativeSuperalgebra X e hp U) r
      (LL.act U S e (fun n=>(hp n).le) hp) (LL.back U S e (fun n=>(hp n).le) hp)
      (X.fields.parity i) := by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let G:=actualNativeSuperalgebra X e hp U
  let p:=X.fields.parity i
  let Fsh (x:Momentum):=actualShiftRows S LL.F (fun n=>(e n)⁻¹ • x)
  let Gsh (x:Momentum):=actualShiftRows S LL.G (fun n=>(e n)⁻¹ • x)
  let rawF:=actualRawEq13_ofRowModel S e hp LL.F (LL.rowF S e hp)
  let rawG:=actualRawEq13_ofRowModel S e hp LL.G (LL.rowG S e hp)
  let rawFx (x:Momentum):=actualRawEq13_shiftRows S e hp LL.F LL.p rawF (fun n=>(e n)⁻¹ • x)
  let rawGx (x:Momentum):=actualRawEq13_shiftRows S e hp LL.G LL.q rawG (fun n=>(e n)⁻¹ • x)
  let RF (x:Momentum):=actualOriginalRowModel_fromRawEq13 S e hp (Fsh x) LL.p (rawFx x)
  let RG (x:Momentum):=actualOriginalRowModel_fromRawEq13 S e hp (Gsh x) LL.q (rawGx x)
  have sF (x:Momentum):
      (actualRowRapid U S e hp (Fsh x) (RF x)).linear T.resolution =
      T.shiftCore x (LL.act U S e (fun n=>(hp n).le) hp) := by
    rw [LL.act_eqRow U S e hp (actualOriginalRowModel_fromRawEq13 S e hp LL.F LL.p rawF)]
    exact actualNativeRawShift U S e hp LL.F LL.p rawF x
  have sG (x:Momentum):
      (actualRowRapid U S e hp (Gsh x) (RG x)).linear T.resolution =
      T.shiftCore x (LL.back U S e (fun n=>(hp n).le) hp) := by
    rw [LL.back_eqRow U S e hp (actualOriginalRowModel_fromRawEq13 S e hp LL.G LL.q rawG)]
    exact actualNativeRawShift U S e hp LL.G LL.q rawG x
  have form (x:Momentum) := actualShiftRows_formal S LL.F LL.G LL.formal (fun n=>(e n)⁻¹ • x)
  change ActualSameCoreLocality T G r (LL.act U S e (fun n=>(hp n).le) hp)
    (LL.back U S e (fun n=>(hp n).le) hp) p
  intro x y hxy
  have hyx : apart (closedBall y r) (closedBall x r) := by
    intro u hu v hv
    have h:=hxy v hv u hu
    rw [norm_sub_rev]
    simpa only [show u 0-v 0=-(v 0-u 0) by ring,neg_sq] using h
  have hsrc (n:ℕ) := actualScaledShiftRows_locality X e hp i f g a r hf hg hRf hRg w x y hyx n
  have hsource (n:ℕ) :
      Fsh y n * Fsh x n = actualParitySign p p • (Fsh x n * Fsh y n) ∧
      Fsh y n * Gsh x n = actualParitySign p p • (Gsh x n * Fsh y n) ∧
      ∀ z:ℂ, Commute (actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) p (Fsh y) n) (Fsh x n) ∧
      Commute (actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) p (Fsh y) n) (Gsh x n) := by
    simpa only [Fsh,Gsh,hLF,hLG,p] using hsrc n
  have hs : actualParitySign p p=actualSameCoreSign p := by cases p <;> rfl
  refine ⟨?_,?_,fun z=>?_⟩
  · rw [←sF y,←sF x,←hs]
    exact actualNativeRow_locality U S e hp (Fsh y) (RF y) (G:=Fsh x) (GA:=Gsh x)
      (FA:=Gsh y) (hG:=RF x) (hGA:=RG x) (hFA:=RG y) (form y) (form x) _
      (fun n=>(hsource n).1)
  · rw [←sF y,←sG x,←hs]
    have formG (n:ℕ) (u v:S.resolution.smooth):
        ⟪(Gsh x n u:H),(v:H)⟫_ℂ=⟪(u:H),(Fsh x n v:H)⟫_ℂ := by
      have h:=congrArg (starRingEnd ℂ) (form x n v u)
      rw [inner_conj_symm,inner_conj_symm] at h
      exact h.symm
    exact actualNativeRow_locality U S e hp (Fsh y) (RF y) (G:=Gsh x) (GA:=Fsh x)
      (FA:=Gsh y) (hG:=RG x) (hGA:=RF x) (hFA:=RG y) (form y) formG _
      (fun n=>(hsource n).2.1)
  · let VF:=actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) p (Fsh y)
    let VG:=actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) p (Gsh y)
    let VA:=fun n=>(if p then 1 else -1:ℂ) • VG n
    let rawV:=actualRawEq13_spinVariation X e hp (Fsh y) LL.p (rawFx y) z p
    let rawW:=actualRawEq13_spinVariation X e hp (Gsh y) LL.q (rawGx y) z p
    let RV:=actualOriginalRowModel_fromRawEq13 S e hp VF (LL.p+1) rawV
    let RA:=actualOriginalRowModel_fromRawEq13 S e hp VA (LL.q+1)
      (actualRawEq13_const_smul S e VG (LL.q+1) rawW (if p then 1 else -1))
    have adjV : ∀ n (u v:S.resolution.smooth),⟪(VF n u:H),(v:H)⟫_ℂ=⟪(u:H),(VA n v:H)⟫_ℂ :=
      actualOriginalScaledVariation_formal S (fun n=>(e n)⁻¹) (X.fields.susy.spin z)
        (X.fields.susy.spin_hermitian z) p (Fsh y) (Gsh y) (form y)
    have hvar:=actualNativeSpin_variation X U e hp (Fsh y) VF (RF y) RV z p (fun _=>rfl)
    have hV : gradedAction (G.spin z) p ((actualRowRapid U S e hp (Fsh y) (RF y)).linear T.resolution) =
        (actualRowRapid U S e hp VF RV).linear T.resolution := by
      have hEq (b:Bool) : gradedAction (G.spin z) b ((actualRowRapid U S e hp (Fsh y) (RF y)).linear T.resolution) =
          gradedDiff (G.spin z) ((actualRowRapid U S e hp (Fsh y) (RF y)).linear T.resolution) b := by cases b <;> rfl
      rw [hEq]
      exact hvar
    rw [←sF y,←sF x,←sG x,hV]
    have formG (n:ℕ) (u v:S.resolution.smooth):
        ⟪(Gsh x n u:H),(v:H)⟫_ℂ=⟪(u:H),(Fsh x n v:H)⟫_ℂ := by
      have h:=congrArg (starRingEnd ℂ) (form x n v u)
      rw [inner_conj_symm,inner_conj_symm] at h
      exact h.symm
    refine ⟨?_,?_⟩
    · have h:=actualNativeRow_locality U S e hp VF RV (G:=Fsh x) (GA:=Gsh x)
        (FA:=VA) (hG:=RF x) (hGA:=RG x) (hFA:=RA) adjV (form x) 1
        (fun n=>by simpa only [one_smul] using ((hsource n).2.2 z).1.eq)
      exact by simpa only [Commute,SemiconjBy,one_smul] using h
    · have h:=actualNativeRow_locality U S e hp VF RV (G:=Gsh x) (GA:=Fsh x)
        (FA:=VA) (hG:=RG x) (hGA:=RF x) (hFA:=RA) adjV formG 1
        (fun n=>by simpa only [one_smul] using ((hsource n).2.2 z).2.eq)
      exact by simpa only [Commute,SemiconjBy,one_smul] using h

#print axioms XuGap.ActualUltraPreHilbert.actualPhysicalPair_sameCoreLocality
end ActualUltraPreHilbert
end XuGap
