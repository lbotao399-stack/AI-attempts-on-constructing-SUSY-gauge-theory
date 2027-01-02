import ActualSameTagRiskReceiver
import YM.CF.Prism.Col

/-! Candidate actual common Canvas same-tag derivative receiver.
The Canvas is selected by the original returnP prior to both charged
input ribbons. No physical action is replaced. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Prism.SameTagRisk
open Siete
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG PhysicalNext.JointLoad Heir Next.Foundations AnalyticBridge.SectorAffine AnalyticBridge.SectorAffine.Offset Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree Cube
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix MatrixOrder Kronecker Classical Matrix.Norms.Frobenius
open Fock SU

/-- Exact same type raw coefficient, prior to any synthetic conversion. -/
def rawCrib {f:Side}(b:Bool)(F:InkD f)(x y:Rock f)(i j:SU.Slot):
    Pane f→ℂ := fun V=>mileT x y b b (F V) i j

def rawCrack {f:Side}(b:Bool)(k:Finset (Dwell f)→ℝ)(x y:Rock f):ℝ :=
  ∑ i:SU.Slot,∑ j:SU.Slot,
    if (b,(x,i))=(b,(y,j)) then 0 else k {(b,(x,i)),(b,(y,j))}

lemma crack_converted {f:Side}(b:Bool)(k:Finset (Dwell f)→ℝ)(x y:Rock f):
    crack (mixedPrice b k) x y=rawCrack b k x y := by
  unfold crack rawCrack
  simp_rw [mixedPrice_tray]
  let flipEquiv:SU.Slot≃SU.Slot := ⟨flipC,flipC,flipC_involutive,flipC_involutive⟩
  cases b
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply Fintype.sum_equiv flipEquiv _ _
    intro i
    simp [sourcePair,seenPair,flipSingle]
  · apply sum_congr rfl
    intro i _
    apply Fintype.sum_equiv flipEquiv _ _
    intro j
    simp [sourcePair,seenPair,flipSingle]

lemma undo_crib {f:Side}(b:Bool)(F:InkD f)(V:Pane f)
    (x y:Rock f)(i j:SU.Slot):
    rawCrib b F x y i j V =
      if b then signC j * crib (receiver b F) x y i (flipC j) V
      else signC i * crib (receiver b F) x y (flipC i) j V := by
  cases b <;>
    simp [receiver_crib,rawCrib,sourceSign,sourcePair,flipSingle,
      flipC_involutive,signC_flip,mileT,signC] <;> split <;> ring

-- Exact original proof receiver on the same Canvas for both charges.
theorem returnP_same (n:ℕ)(u:ℝ)(p:2≤n)(ht:1≤u)
    (u0:Ket SU.Aux)(hu0:‖u0‖=1):
    ∃ C:ℝ,1≤C ∧ ∀ {c f:Side} {S:StepData (More c) (More f)}
      {T:Tube SU.group S}{V:Pane c}{P B:BudgetPoint}{X:Hub f}
      {Y:Support (More c)}{U:Pane c→Pane f}{L:Side}{ℓ:ℕ}{a:ℝ},
      Fame B P T u ((L.val:ℝ)⁻¹^2) n X Y V U L ℓ a →
      Nonwrapping X.val.2 X.val.1 → n≤P.order → B.order=n →
      4≤(More f).val →
      ∃ g:Seat c→SU.E, Heir.Canvas B (S.ratio.parent X.val.1) ℓ V g n a ∧
      ∀ {F:InkD f}{h v:ℝ}, EvenSource.EvenPressB P X F h v → 0≤h →
      ∀ k:Finset (Dwell f)→ℝ,(∀ i,0≤k i)→(∀ U,BedP P U F X k) →
      ∀ x y:Rock f,Cube.node x.1∈X.val.2→Cube.node y.1∈X.val.2→
      ∀ b:Bool,∀ i j:SU.Slot,
      Signs B (S.ratio.parent X.val.1)
        (fun w=>rawCrib b F x y i j
          (Lattice.gauge (g ∘ S.ratio.parent) (U (increment V w))) -
          rawCrib b F x y i j 1)
        (C*(L.val:ℝ)⁻¹^2*rawCrack b k x y) := by
  obtain ⟨C,hC,h⟩:=Prism.returnP n u p ht
  refine ⟨C,hC,@fun c f S T V P B X Y U L ℓ a hf hn hP hB hs=>?_⟩
  obtain ⟨g,hg,hret⟩:=h hf hn hP hB hs
  refine ⟨g,hg,@fun F h v he hh k hk hb x y hx hy b i j=>?_⟩
  have hpress:=receiver_press_actual hu0 he hh b
  have hbed:=receiver_bed hb b
  have hnon:=mixedPrice_nonneg b k hk
  cases b
  · have h0:=hret hpress (mixedPrice false k) hnon hbed x y hx hy (flipC i) j
    rw [crack_converted] at h0
    have h1:=signs_unit h0 (signC i) (signC_norm i)
    convert h1 using 1
    funext w
    simp only [undo_crib,false_eq_true,if_false]
    ring
  · have h0:=hret hpress (mixedPrice true k) hnon hbed x y hx hy i (flipC j)
    rw [crack_converted] at h0
    have h1:=signs_unit h0 (signC j) (signC_norm j)
    convert h1 using 1
    funext w
    simp only [undo_crib,if_true]
    ring

end YM.CF.Prism.SameTagRisk
