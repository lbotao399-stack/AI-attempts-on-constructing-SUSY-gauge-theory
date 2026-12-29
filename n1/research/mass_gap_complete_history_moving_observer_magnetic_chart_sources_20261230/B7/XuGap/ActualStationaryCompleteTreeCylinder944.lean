import XuGap.ActualStationaryCompleteRawRead944
import XuGap.ActualStationaryWholeTagTreeMarginal944

/-! Original full raw source restricted only to its actually retained
site/bond/TREE and sampled link queries. Trees are true independent
per-cell chosen data, not suppressed altogether. Retained bond
likelihood, predictor Q and observer must factor through the given
rosters; no artificial independence of complete signed history. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteTreeCylinder944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryWholeTagTreeMarginal944
variable {n m:ℕ} {A B T:Type}[Fintype A][Fintype B][Fintype T]
variable {I J:Type*}[Fintype I][Fintype J] {S O:Type*} {y:ℝ}

theorem complete_raw_retained_tree_cylinder
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
      (K:=I⊕J) S O y) (hy:0≤y) (x:S)
    (p:Site m→Prop) (r:Link m→Prop) (q:Site m→Prop)
    [DecidablePred p][DecidablePred r][DecidablePred q]
    (w:Site m→T→ℝ)(hw:∀ k,∑ a,w k a=1)
    (hTree:∀ i j k,D.t x (D.U x) i j k=∏ z,w z (k z))
    (bLocal:({z:Site m//p z}→A)→{e:Link m//r e}→B→ℝ)
    (hB:∀ i (e:{e:Link m//r e}) a,D.b x (D.U x) i e a=
      bLocal (fun z=>i z) e a)
    (qLocal:({z:Site m//p z}→A)→({e:Link m//r e}→B)→({z:Site m//q z}→T)→I→SU2)
    (hQ:∀ R:OriginalWholeTag944 m A B (Site m→T),D.Q x R∘Sum.inl=
      qLocal (fun z=>R.1 z) (fun e=>R.2.1 e) (fun z=>R.2.2 z))
    (F:O→ℂ) (hF:D.Adm F)
    (f:({z:Site m//p z}→A)→({e:Link m//r e}→B)→({z:Site m//q z}→T)→(I→SU2)→ℂ)
    (hRead:∀ R V,F (D.out x R V)=
      f (fun z=>R.1 z) (fun e=>R.2.1 e) (fun z=>R.2.2 z) (V∘Sum.inl)):
    D.read F x=∑ i:({z:Site m//p z}→A),∑ j:({e:Link m//r e}→B),∑ k:({z:Site m//q z}→T),
      (∫ V:I→SU2,f i j k V*(originalRawRosterDensity944 y (qLocal i j k) V:ℂ)
        ∂(Measure.pi fun _ :I=>gaugeHaar))*
      (∏ z:{z:Site m//p z},(D.s x (D.U x) z (i z):ℂ))*
      (∏ e:{e:Link m//r e},(bLocal i e (j e):ℂ))*
      (∏ z:{z:Site m//q z},(w z (k z):ℂ)):=by
  rw [complete_raw_link_marginal D hy F hF x
    (fun R V=>f (fun z=>R.1 z) (fun e=>R.2.1 e) (fun z=>R.2.2 z) V) hRead]
  simp_rw [hQ,originalWholeWeight944,hTree]
  exact nativeWholeTag_retained_tree_marginal p r q (D.s x) (D.b x) w (D.U x)
    bLocal (D.hs x) (D.hb x) hw hB
    (fun i j k=>∫ V:I→SU2,
      f i j k V*(originalRawRosterDensity944 y (qLocal i j k) V:ℂ)
      ∂(Measure.pi fun _ :I=>gaugeHaar))

end XuGap.ActualStationaryCompleteTreeCylinder944
end
#print axioms XuGap.ActualStationaryCompleteTreeCylinder944.complete_raw_retained_tree_cylinder
