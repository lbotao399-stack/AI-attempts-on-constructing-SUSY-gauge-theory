import XuGap.ActualStationaryCompleteRawRead944
import XuGap.ActualStationaryCompleteRepairRead944

/-! Every decorated coefficient queries a different physical subset
of one original complete raw sampled-link roster. This exact
reindexing permits that split WITHOUT a new CompleteRawStep
chosen independently for each coefficient. The original whole
site/bond/TREE assignments and repair sample stay fixed. -/
noncomputable section
namespace XuGap.ActualCompleteRawRosterReindex
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualRepairInstructionJoint948

variable {K K' : Type*} [Fintype K] [Fintype K']

def rosterEquiv (e:K'≃K) : (K'→SU2)≃ᵐ(K→SU2) :=
  MeasurableEquiv.piCongrLeft (fun _ : K=>SU2) e

theorem rosterEquiv_read (e:K'≃K)(V:K'→SU2)(k:K) :
    rosterEquiv e V k=V (e.symm k):=by
  have hh:=MeasurableEquiv.piCongrLeft_apply_apply e (β:=fun _ : K=>SU2) V (e.symm k)
  change rosterEquiv e V (e (e.symm k))=V (e.symm k) at hh
  simpa using hh

theorem rosterEquiv_preserving (e:K'≃K):
    MeasurePreserving (rosterEquiv e) (Measure.pi fun _ : K'=>gaugeHaar)
      (Measure.pi fun _ : K=>gaugeHaar):=
  measurePreserving_piCongrLeft (fun _ : K=>gaugeHaar) e

theorem raw_density_reindex (y:ℝ)(e:K'≃K)(Q:K→SU2)(V:K'→SU2):
    originalRawRosterDensity944 y (Q∘e) V =
      originalRawRosterDensity944 y Q (rosterEquiv e V):=by
  unfold originalRawRosterDensity944
  exact Fintype.prod_equiv e _ _ (fun k=>by
    simp [rosterEquiv_read,Function.comp_apply])

variable {n m : ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]
variable {S O:Type*} {y:ℝ}

/-- A reindex of the physical sampled link coordinates only. All
tag and tree data and the exact original observer are unchanged. -/
def reindex (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T)
    (K:=K) S O y)(e:K'≃K):
    CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K') S O y where
  U:=D.U
  s:=D.s
  b:=D.b
  t:=D.t
  Q:=fun x R=>D.Q x R∘e
  out:=fun x R V=>D.out x R (rosterEquiv e V)
  hs:=D.hs
  hb:=D.hb
  ht:=D.ht
  Adm:=D.Adm
  integral:=by
    intro x F hF R
    have h:Integrable (fun V:K→SU2=>F (D.out x R V)*
      (originalRawRosterDensity944 y (D.Q x R) V:ℂ))
      (Measure.pi fun _ : K=>gaugeHaar):=D.integral x F hF R
    have hh:=((rosterEquiv_preserving e).integrable_comp_emb
      (rosterEquiv e).measurableEmbedding).mpr h
    simpa only [Function.comp_apply,raw_density_reindex] using hh

theorem reindex_read (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T)
    (K:=K) S O y)(e:K'≃K)(F:O→ℂ)(x:S):
    (reindex D e).read F x=D.read F x:=by
  unfold CompleteRawStep.read
  apply Finset.sum_congr rfl
  intro R _
  change
    (∫ V:K'→SU2,F (D.out x R (rosterEquiv e V))*
      (originalRawRosterDensity944 y (D.Q x R∘e) V:ℂ)
      ∂(Measure.pi fun _ : K'=>gaugeHaar))*
      (originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R:ℂ)=_
  simp_rw [raw_density_reindex]
  rw [(rosterEquiv_preserving e).integral_comp'
      (fun V=>F (D.out x R V)*(originalRawRosterDensity944 y (D.Q x R) V:ℂ))]

variable {C Aux G X:Type*} [Fintype C][DecidableEq C]
  [Fintype Aux][DecidableEq Aux][Fintype G][Fintype X]

theorem reindex_complete_repair_read
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T)
      (K:=K) S O y)(e:K'≃K)(len:C→ℕ)
    (F:O→Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→ℂ)(x:S):
    completeRepairRead (reindex D e) len F x=completeRepairRead D len F x:=
  reindex_read D e (fun o=>repairAuxRead len (F o)) x

/-- The canonical actual query/complement roster; no abstract
equivalence between unrelated physical sampled-link banks. -/
def queryComplementEquiv (pick:K→Prop)[DecidablePred pick]:
    ({k:K//pick k}⊕{k:K//¬pick k})≃K where
  toFun:=Sum.elim Subtype.val Subtype.val
  invFun k:=if h:pick k then Sum.inl ⟨k,h⟩ else Sum.inr ⟨k,h⟩
  left_inv z:=by
    rcases z with a|a
    · simp [a.property]
    · simp [a.property]
  right_inv k:=by
    by_cases h:pick k <;> simp [h]

end XuGap.ActualCompleteRawRosterReindex
end
#print axioms XuGap.ActualCompleteRawRosterReindex.reindex_read
#print axioms XuGap.ActualCompleteRawRosterReindex.reindex_complete_repair_read
