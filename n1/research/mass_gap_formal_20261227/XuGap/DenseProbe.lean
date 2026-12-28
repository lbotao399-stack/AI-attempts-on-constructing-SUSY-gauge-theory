import XuGap.BufferedState
import XuGap.PointEvaluation
import XuGap.StrongMoments

/-!
# Testing at positive Euclidean distance suffices on a dense family of exterior states
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)


theorem MultipletChart.buffered_ext (D : Set H) (hd : Dense D) {s v : V}
    (h : ∀ x ∈ D, ∀ y ∈ D, C.point s (J.buffered x) (J.buffered y) =
      C.point v (J.buffered x) (J.buffered y)) (a b : J.resolution.smooth) :
    C.point s a b = C.point v a b := by
  have allH (u w : H) : C.point s (J.buffered u) (J.buffered w) =
      C.point v (J.buffered u) (J.buffered w) := by
    obtain ⟨x,hx,xt⟩ := mem_closure_iff_seq_limit.mp (hd u)
    obtain ⟨y,hy,yt⟩ := mem_closure_iff_seq_limit.mp (hd w)
    have lim (t : V) : Tendsto (fun n => C.point t (J.buffered (x n)) (J.buffered (y n)))
        atTop (𝓝 (C.point t (J.buffered u) (J.buffered w))) :=
      (J.buffered_form (Z.fields.form (C.label false t)) 0 xt yt).add
        (J.buffered_form (Z.fields.form (C.label true t)) 0 xt yt)
    exact tendsto_nhds_unique ((lim s).congr' (Eventually.of_forall
      (fun n => h _ (hx n) _ (hy n)))) (lim v)
  have lim (t : V) : Tendsto (fun n : ℕ => C.point t ((J.input n).includeBand a)
      ((J.input n).includeBand b)) atTop (𝓝 (C.point t a b)) :=
    (J.form_limit tendsto_natCast_atTop_atTop (Z.fields.form (C.label false t)) 0 a b).add
      (J.form_limit tendsto_natCast_atTop_atTop (Z.fields.form (C.label true t)) 0 a b)
  refine tendsto_nhds_unique ((lim s).congr' (Eventually.of_forall ?_)) (lim v)
  intro n
  have e := allH (J.read (undoBuffer n) a) (J.read (undoBuffer n) b)
  rw [J.buffered_cut,J.buffered_cut] at e
  exact e

#print axioms XuGap.MultipletChart.buffered_ext

end XuGap
