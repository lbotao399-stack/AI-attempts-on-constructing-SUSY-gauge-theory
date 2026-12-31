import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Pi
import TargetReconstruction.Statements.PointsFromWords

/-! The actual smooth selected G is the literal canonical
pointsOf W (not merely one possible representative on charts).
A genuine normalized test exists at every positive radius, and
the all-profile limit is unique. No coincident point field. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex MeasureTheory Filter
open scoped Topology ContDiff SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem actualProfileAtExists (r : ℝ) (hr : 0<r) (a : Space) :
    ∃ η : Test,ProfileAt r a η := by
  let b : ContDiffBump a := ⟨r/4,r/2,by positivity,by linarith⟩
  let f : Space→ℝ := b.normed volume
  have hcompact : HasCompactSupport (fun y=>((f y:ℝ):ℂ)) :=
    b.hasCompactSupport_normed.comp_left (g:=Complex.ofReal) (by simp)
  have hsmooth : ContDiff ℝ ∞ (fun y=>((f y:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  let η : Test := hcompact.toSchwartzMap hsmooth
  refine ⟨η,?_,?_,?_⟩
  · have hs : Function.support (⇑η)=Function.support f := by
      ext x
      change ((f x:ℝ):ℂ)≠0 ↔ f x≠0
      simp
    change closure (Function.support (⇑η))⊆Metric.closedBall a r
    rw [hs]
    change tsupport f⊆Metric.closedBall a r
    rw [b.tsupport_normed_eq]
    exact Metric.closedBall_subset_closedBall (by change r/2≤r; linarith)
  · intro x
    exact ⟨f x,b.nonneg_normed _,rfl⟩
  · change (∫ x,Complex.ofRealCLM (f x))=1
    rw [Complex.ofRealCLM.integral_comp_comm b.integrable_normed]
    change (((∫ x,f x):ℝ):ℂ)=(1:ℂ)
    rw [b.integral_normed]
    norm_num

theorem actualProfileAtMono {r s : ℝ} (h : r ≤ s) (a : Space)
    (η : Test) (hη : ProfileAt r a η) : ProfileAt s a η :=
  ⟨hη.1.trans (Metric.closedBall_subset_closedBall h),hη.2⟩

omit [AddCommGroup V] [Module ℂ V] in
/-- All-profile point source is genuinely unique (the existence
of actual profiles precludes vacuous uniqueness). -/
theorem actualIsPointValueUnique (W : Word V→ℂ) {k : ℕ}
    (x : Fin k→Space) (v : Fin k→V) (L M : ℂ)
    (hL : IsPointValue W x v L) (hM : IsPointValue W x v M) : L=M := by
  classical
  by_contra h
  have hp : 0<‖L-M‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨r,hr,hl⟩ := hL (‖L-M‖/3) (by positivity)
  obtain ⟨s,hs,hm⟩ := hM (‖L-M‖/3) (by positivity)
  choose g hg using fun i : Fin k=>actualProfileAtExists (min r s) (lt_min hr hs) (x i)
  let z := W (List.ofFn fun i=>(v i,g i))
  have h1 : ‖z-L‖≤‖L-M‖/3 := hl g
    (fun i=>actualProfileAtMono (min_le_left _ _) _ _ (hg i))
  have h2 : ‖z-M‖≤‖L-M‖/3 := hm g
    (fun i=>actualProfileAtMono (min_le_right _ _) _ _ (hg i))
  have ht : L-M=(L-z)+(z-M) := by ring
  have hn : ‖L-z‖=‖z-L‖ := norm_sub_rev _ _
  have hb : ‖L-M‖≤‖z-L‖+‖z-M‖ := by
    rw [ht]
    exact (norm_add_le _ _).trans_eq (by rw [hn])
  linarith

/-- The point kernel constructed by actual strict chart reads
equals the target's canonical point continuation at distinct
points. The point-profile estimate is supplied by the actual
integral read and local continuity, not by a new selectand. -/
theorem actualPointsOfEq (W : Word V→ℂ) (G : Points V)
    (hG : ∀ k (x : Fin k→Space),Function.Injective x→
      ∀ v,IsPointValue W x v (G k x v))
    (k : ℕ) (x : Fin k→Space) (hx : Function.Injective x) :
    pointsOf W k x=G k x := by
  classical
  have h : Function.Injective x ∧ ∃ M : MultilinearMap ℂ (fun _ : Fin k=>V) ℂ,
      ∀ v,IsPointValue W x v (M v) := ⟨hx,G k x,hG k x hx⟩
  unfold pointsOf
  rw [dif_pos h]
  ext v
  exact actualIsPointValueUnique W x v _ _ (h.2.choose_spec v) (hG k x hx v)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualProfileAtExists
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualIsPointValueUnique
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPointsOfEq
