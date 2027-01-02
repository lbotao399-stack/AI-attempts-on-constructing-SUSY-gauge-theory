import ActualOldNativeGraphAlignedFineReadCore432
import OriginalActualNativeQuaternionChord851
import OriginalActualRepairPathCompatibility851
import Mathlib.Tactic

namespace XuGap.ActualRepairReferenceMeasurable851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
theorem chordContinuous : Continuous chord := by
  unfold chord traceReal fundamental ActualSU2HaarU01.mat
  fun_prop
end XuGap.ActualRepairReferenceMeasurable851
#print axioms XuGap.ActualRepairReferenceMeasurable851.chordContinuous

/-! Actual finite sup-net for one local original repair cell. Build
a single compact SU2 net, take its finite product only over actual
cell vertices, extend outside by identity (never read outside).
The actual two-endpoint chord triangle costs exactly 2epsilon,
so a genuine geometric boundary fit with margin yields a real
candidate in the predetermined finite frame list. -/
namespace XuGap.ActualRepairLocalNet851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
 ActualRepairPathCompatibility851 ActualRepairedGaugeFrame851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
 ActualRepairReferenceMeasurable851
open Set
noncomputable section

theorem chordOne:chord (1:SU2)=0:=by
  unfold chord traceReal
  rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
  norm_num [Matrix.trace,Fin.sum_univ_two]

theorem actualCompactGroupNet (ε:ℝ)(he:0<ε):
    ∃s:Finset SU2,∀u:SU2,∃v∈s,chord (u*v⁻¹)<ε:=by
  classical
  let B:=fun v:SU2=>{u:SU2|chord (u*v⁻¹)<ε}
  have hOpen(v:SU2):IsOpen (B v):=by
    apply isOpen_lt _ continuous_const
    exact chordContinuous.comp (continuous_id.mul continuous_const)
  have hcov:(univ:Set SU2)⊆⋃v,B v:=by
    intro u _
    apply mem_iUnion.mpr
    refine ⟨u,?_⟩
    change chord (u*u⁻¹)<ε
    rw [mul_inv_cancel,chordOne]
    exact he
  obtain ⟨s,hs⟩:=isCompact_univ.elim_finite_subcover B hOpen hcov
  refine ⟨s,?_⟩
  intro u
  have hu:=hs (mem_univ u)
  rcases mem_iUnion.mp hu with ⟨v,hv⟩
  rcases mem_iUnion.mp hv with ⟨hm,hov⟩
  exact ⟨v,hm,hov⟩

variable {n:ℕ}[NeZero n]

def extendLocal (S:Finset (Site n))(s:Finset SU2)(f:↥S→↥s):Site n→SU2:=
  fun x=>if hx:x∈S then (f ⟨x,hx⟩).val else 1

def localNet (S:Finset (Site n))(s:Finset SU2):Finset (Site n→SU2):=by
  classical
  exact Finset.univ.image (extendLocal S s)

omit [NeZero n] in
theorem localNetCard (S:Finset (Site n))(s:Finset SU2):
    (localNet S s).card≤s.card^S.card:=by
  classical
  unfold localNet
  apply Finset.card_image_le.trans_eq
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]

omit [NeZero n] in
theorem localNetApprox (S:Finset (Site n))(s:Finset SU2)(ε:ℝ)
    (hnet:∀u:SU2,∃v∈s,chord (u*v⁻¹)≤ε)(g:Site n→SU2):
    ∃f∈localNet S s,∀x∈S,chord (g x*(f x)⁻¹)≤ε:=by
  classical
  have h (x:↥S):∃v:↥s,chord (g x.val*v.val⁻¹)≤ε:=by
    obtain ⟨v,hv,hc⟩:=hnet (g x.val)
    exact ⟨⟨v,hv⟩,hc⟩
  choose f hf using h
  refine ⟨extendLocal S s f,?_,?_⟩
  · apply Finset.mem_image.mpr
    exact ⟨f,Finset.mem_univ _,rfl⟩
  · intro x hx
    unfold extendLocal
    rw [dif_pos hx]
    exact hf ⟨x,hx⟩

theorem approxGaugeFrameEdge (U:Config n)(g f:Site n→SU2)(e:Link n)(ε R:ℝ)
    (hx:chord (g e.1*(f e.1)⁻¹)≤ε)
    (hy:chord (g (advance e.1 e.2)*(f (advance e.1 e.2))⁻¹)≤ε)
    (hfit:chord (gaugeFrame g U e)≤R):
    chord (gaugeFrame f U e)≤R+2*ε:=by
  let x:=e.1
  let y:=advance e.1 e.2
  have hrel:chord (gaugeFrame g U e*(gaugeFrame f U e)⁻¹)≤2*ε:=by
    unfold gaugeFrame
    have h:=relativeChordMul (g x*U e) ((g y)⁻¹) (f x*U e) ((f y)⁻¹)
    rw [relativeChordInv] at h
    have h1:(g x*U e)*(f x*U e)⁻¹=g x*(f x)⁻¹:=by group
    rw [h1] at h
    exact h.trans (by change chord (g x*(f x)⁻¹)+chord (g y*(f y)⁻¹)≤_; linarith)
  have hh:=nativeChordMul ((gaugeFrame g U e*(gaugeFrame f U e)⁻¹)⁻¹) (gaugeFrame g U e)
  rw [chordInv] at hh
  have he:(gaugeFrame g U e*(gaugeFrame f U e)⁻¹)⁻¹*gaugeFrame g U e=gaugeFrame f U e:=by group
  rw [he] at hh
  linarith

variable {Cell:Type}(C:CellComplex (n:=n) (Cell:=Cell))

def vertices (c:Cell):Finset (Site n):=
  (C.closure c).biUnion (fun e=>{e.1,advance e.1 e.2})

theorem boundaryNetExist (U:Config n)(c:Cell)(R ε:ℝ)(s:Finset SU2)
    (hnet:∀u:SU2,∃v∈s,chord (u*v⁻¹)≤ε)
    (hg:∃g:Site n→SU2,boundaryFit C U c g (R-2*ε)):
    ∃f∈localNet (vertices C c) s,boundaryFit C U c f R:=by
  obtain ⟨g,hg⟩:=hg
  obtain ⟨f,hf,happrox⟩:=localNetApprox (vertices C c) s ε hnet g
  refine ⟨f,hf,?_⟩
  intro e he hb
  have hx:e.1∈vertices C c:=Finset.mem_biUnion.mpr ⟨e,he,by simp⟩
  have hy:advance e.1 e.2∈vertices C c:=Finset.mem_biUnion.mpr ⟨e,he,by simp⟩
  have hh:=approxGaugeFrameEdge U g f e ε (R-2*ε) (happrox _ hx) (happrox _ hy) (hg e he hb)
  exact hh.trans (by linarith)

end
end XuGap.ActualRepairLocalNet851
#print axioms XuGap.ActualRepairLocalNet851.actualCompactGroupNet
#print axioms XuGap.ActualRepairLocalNet851.localNetCard
#print axioms XuGap.ActualRepairLocalNet851.localNetApprox
#print axioms XuGap.ActualRepairLocalNet851.approxGaugeFrameEdge
#print axioms XuGap.ActualRepairLocalNet851.boundaryNetExist
