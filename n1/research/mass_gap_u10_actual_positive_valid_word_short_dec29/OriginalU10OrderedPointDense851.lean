import XuGap.OriginalU10PointWordMargin851
import XuGap.OriginalU10PointWordIntegral851
import Mathlib.Data.List.OfFn
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory
variable {ι H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Time-ordered distinct positive Euclidean configuration of the actual
point-word source in original Operators Lemma2(c). -/
def originalU10OrderedConfig851 {n:ℕ} (p:Fin n→Momentum):Prop:=
  (∀ j,0<p j 0) ∧ ∀ ⦃i j:Fin n⦄, i<j→p i 0<p j 0
structure OriginalU10PointWord851 (ι:Type) where
  length:ℕ
  field:Fin length→ι
  pos:Fin length→Momentum
  order:originalU10OrderedConfig851 pos
variable (G:OriginalU10ValidWordChart851 (OriginalU10AdmittedLabel851 ι))
 (hG:∀ L,G.valid L↔originalU10TimedValid851 (fun A=>A.val.lo) (fun A=>A.val.hi) L)
 (read:OriginalU10ValidIndex851 G→H)
 (V:∀ n:ℕ,(Fin n→ι)→(Fin n→Momentum)→H)
 (hV:∀ n f,ContinuousOn (V n f) {p|originalU10OrderedConfig851 p})
 (hPoint:Dense (↑(Submodule.span ℂ (Set.range (fun P:OriginalU10PointWord851 ι=>V P.length P.field P.pos))):Set H))
 (hRead:∀ P:OriginalU10PointWord851 ι,∀ r:ℝ,∀ hr:0<r,
     ∀ hL:G.valid (List.ofFn fun j=>originalU10AdmittedPointBump851 (P.field j) (P.pos j) r hr),
       read ⟨_,hL⟩=∫ x,originalU10PointWordWeight851 P.pos r hr x • V P.length P.field x ∂volume)
/-- A compact product of sufficiently small balls lies inside the
strictly positive ordered configuration domain. -/
theorem originalU10PointBox_ordered851 {n:ℕ}(p:Fin n→Momentum)(r:ℝ)
    (h0:∀ j,r<p j 0)(hgap:∀ ⦃i j:Fin n⦄,i<j→p i 0+2*r<p j 0)
    (x:Fin n→Momentum)(hx:x∈Set.pi Set.univ (fun j=>Metric.closedBall (p j) r)):
    originalU10OrderedConfig851 x:=by
  have hd:∀ j,|x j 0-p j 0|≤r:=by
    intro j
    have h:=hx j (Set.mem_univ _)
    change dist (x j) (p j)≤r at h
    rw [dist_eq_norm] at h
    exact (show |x j 0-p j 0|≤‖x j-p j‖ by
      simpa [PiLp.sub_apply,Real.norm_eq_abs] using (PiLp.norm_apply_le (x j-p j) 0)).trans h
  constructor
  · intro j;linarith [(abs_le.mp (hd j)).1,h0 j]
  · intro i j hij;linarith [(abs_le.mp (hd i)).2,(abs_le.mp (hd j)).1,hgap hij]
/-- Open configuration chart in ordinary finite product topology. -/
theorem originalU10OrderedConfig_open851 (n:ℕ):IsOpen {p:Fin n→Momentum | originalU10OrderedConfig851 p}:=by
  classical
  have hc (j:Fin n):Continuous (fun p:Fin n→Momentum=>p j 0):=
    (PiLp.proj (p:=2) (β:=fun _:Fin 4=>ℝ) (𝕜:=ℝ) (0:Fin 4)).continuous.comp (continuous_apply j)
  have h0:IsOpen (⋂ j:Fin n,{p:Fin n→Momentum|0<p j 0}):=
    isOpen_iInter_of_finite (fun j=>isOpen_lt continuous_const (hc j))
  have hGaps:IsOpen (⋂ i:Fin n,⋂ j:Fin n,{p:Fin n→Momentum|i<j→p i 0<p j 0}):=by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases h:i<j
    · simpa [h] using (isOpen_lt (hc i) (hc j))
    · simp [h]
  have he:{p:Fin n→Momentum | originalU10OrderedConfig851 p}=
    (⋂ j:Fin n,{p:Fin n→Momentum|0<p j 0}) ∩
      (⋂ i:Fin n,⋂ j:Fin n,{p:Fin n→Momentum|i<j→p i 0<p j 0}):=by
    ext p;simp [originalU10OrderedConfig851]
  rw [he];exact h0.inter hGaps
include hG hV hPoint hRead in
/-- Original Operators Lemma2(c) supplies only the true point-word
source and its continuity/integral read. The actual admitted physical
compact positive-word density follows by explicit normalized bumps,
not as an independent physical or selected assumption. -/
theorem originalU10OrderedPointWordDense851:
    Dense (↑(Submodule.span ℂ (Set.range read)):Set H):=by
  apply originalU10AdmittedWordDense851 G read
    (fun P:OriginalU10PointWord851 ι=>V P.length P.field P.pos) hPoint
  intro P ε hε
  have hc:ContinuousAt (V P.length P.field) P.pos:=
    (hV P.length P.field).continuousAt ((originalU10OrderedConfig_open851 P.length).mem_nhds P.order)
  obtain ⟨d,hd,hD⟩:=Metric.continuousAt_iff.mp hc (ε/2) (by linarith)
  let L:=List.ofFn (fun j:Fin P.length=> (P.field j,P.pos j))
  have h0:∀ p∈L,0<p.2 0:=by
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨j,rfl⟩
    exact P.order.1 j
  have hg:L.Pairwise (fun p q=>p.2 0<q.2 0):=by
    dsimp only [L];rw [List.pairwise_ofFn];exact P.order.2
  obtain ⟨r,hr,hrd,hr0,hrg⟩:=originalU10OrderedPointWordMargin851 L (fun p=>p.2 0) h0 hg d hd
  have hL:G.valid (List.ofFn fun j=>originalU10AdmittedPointBump851 (P.field j) (P.pos j) r hr):=by
    rw [hG]
    have hh:=originalU10PointBumpWord_valid851 r hr L hr0 hrg
    simpa [L,List.map_ofFn] using hh
  refine ⟨⟨_,hL⟩,?_⟩
  rw [hRead P r hr hL,norm_sub_rev]
  have hcK:ContinuousOn (V P.length P.field) (Set.pi Set.univ (fun j=>Metric.closedBall (P.pos j) r)):=by
    apply (hV P.length P.field).mono
    intro x hx
    have hr0':∀ j,r<P.pos j 0:=fun j=>hr0 _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    have hrg':∀ ⦃i j:Fin P.length⦄,i<j→P.pos i 0+2*r<P.pos j 0:=by
      dsimp only [L] at hrg;rw [List.pairwise_ofFn] at hrg;exact hrg
    exact originalU10PointBox_ordered851 P.pos r hr0' hrg' x hx
  have hclose:∀ x∈Set.pi Set.univ (fun j=>Metric.closedBall (P.pos j) r),‖V P.length P.field x-V P.length P.field P.pos‖≤ε/2:=by
    intro x hx
    have hdle:dist x P.pos≤r:= (dist_pi_le_iff hr.le).2 (fun j=>hx j (Set.mem_univ _))
    have hh:‖V P.length P.field x-V P.length P.field P.pos‖<ε/2:=by
      simpa [dist_eq_norm] using hD (hdle.trans_lt hrd)
    exact hh.le
  exact (originalU10PointWeightApprox851 P.pos r hr (V P.length P.field) hcK (ε/2) hclose).trans_lt (by linarith)
#print axioms originalU10PointBox_ordered851
#print axioms originalU10OrderedConfig_open851
#print axioms originalU10OrderedPointWordDense851
end
end XuGap.NativeSchwartz
