import ExactContacts.ColourReal
import ExactContacts.PatchUniform
import XuGap.ActualU1SourceWellDefinedU01

/-!
# Uniform complex continuation inside a fixed two-disc
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1SourceWellDefinedU01

theorem cross_continuous : Continuous cross := by
  apply continuous_matrix
  intro i j
  exact Complex.continuous_ofReal.comp (continuous_const.mul
    (traceReal_continuous.comp (continuous_const.mul
      ((fundamental_continuous.mul continuous_const).add
        (continuous_const.mul fundamental_continuous.matrix_conjTranspose)))))

theorem adj_continuous : Continuous adMatrix :=
  continuous_matrix fun i j => Complex.continuous_ofReal.comp (adjColor_continuous i j)

theorem denom_continuous : Continuous (fun p : SU2 × ℂ => denom p.1 p.2) :=
  continuous_const.sub ((continuous_snd.mul (continuous_const.sub continuous_snd)).mul
    ((Complex.continuous_ofReal.comp (continuous_const.sub
      (fundamental_continuous.comp continuous_fst)).norm).pow _))

theorem numerator_continuous : Continuous (fun p : SU2 × ℂ => numerator p.1 p.2) :=
  ((((continuous_const.sub continuous_snd).pow _).smul continuous_const).add
    ((continuous_snd.mul (continuous_const.sub continuous_snd)).smul
      (cross_continuous.comp continuous_fst))).add
      ((continuous_snd.pow _).smul (adj_continuous.comp continuous_fst))

theorem colour_continuous {p : SU2 × ℂ} (h : denom p.1 p.2 ≠ 0) :
    ContinuousAt (fun q : SU2 × ℂ => colour q.1 q.2) p :=
  (denom_continuous.continuousAt.inv₀ h).smul numerator_continuous.continuousAt

theorem safe {δ : ℝ} (e : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : SU2, ‖(1:Mat2)-fundamental u‖ < r →
    ∀ z : ℂ, ‖z‖ ≤ 2 → denom u z ≠ 0 ∧ ‖colour u z - 1‖ < δ ∧ ‖(colour u z)ᵀ - 1‖ < δ := by
  let S := {q : SU2 × ℂ | denom q.1 q.2 ≠ 0 ∧
    ‖colour q.1 q.2 - 1‖ < δ ∧ ‖(colour q.1 q.2)ᵀ - 1‖ < δ}
  have m : ({1} : Set SU2) ×ˢ closedBall (0:ℂ) 2 ⊆ interior S := by
    rintro ⟨u,z⟩ ⟨hu,_⟩
    change u = 1 at hu
    subst u
    have d : denom 1 z ≠ 0 := by simp [denom,fund_one]
    have c := colour_continuous (p:=(1,z)) d
    have i : ContinuousAt (fun q : SU2 × ℂ => (colour q.1 q.2)ᵀ) (1,z) :=
      (continuous_id.matrix_transpose (m:=Fin 3) (n:=Fin 3) (R:=ℂ)).continuousAt.comp c
    have y : ‖colour 1 z - 1‖ < δ := by simpa [colour_one] using e
    have w : ‖(colour 1 z)ᵀ - 1‖ < δ := by simpa [colour_one] using e
    apply mem_interior_iff_mem_nhds.mpr
    exact (denom_continuous.continuousAt.eventually (eventually_ne_nhds d)).and
      (((c.sub continuousAt_const).norm.eventually (gt_mem_nhds y)).and
        ((i.sub continuousAt_const).norm.eventually (gt_mem_nhds w)))
  obtain ⟨A,B,o,_,a,b,k⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) isOpen_interior m
  obtain ⟨r,p,h⟩ := near_zero (continuous_const.sub fundamental_continuous).norm
    (fun _ => norm_nonneg _) o (by
      intro u s
      exact a ((show u = 1 from XuGap.ActualSU2HaarU01.mat_injective
        (sub_eq_zero.mp (norm_eq_zero.mp s)).symm) : u ∈ ({1}:Set SU2)))
  exact ⟨r,p,fun u hu z hz => (show (u,z) ∈ S from interior_subset (k
    (show (u,z) ∈ A ×ˢ B from ⟨h u hu,b (by simpa using hz)⟩)))⟩

end ExactContacts.Radial
