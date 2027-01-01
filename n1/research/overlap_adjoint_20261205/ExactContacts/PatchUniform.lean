import ExactContacts.ChordMeasurable
import HaarPatch

/-!
# Uniform continuity in the physical link chord
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open MeasureTheory XuGap.MagneticGrid XuGap.ActualU1GaugeContinuityU01
variable {n : ℕ} {r ε : ℝ} {V U W : Config n}

theorem near_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {q : X → ℝ} (c : Continuous q) (a : ∀ x, 0 ≤ q x)
    {T : Set X} (o : IsOpen T) (p : ∀ x, q x = 0 → x ∈ T) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, q x < d → x ∈ T := by
  by_cases h : Tᶜ.Nonempty
  · obtain ⟨x,b,m⟩ := o.isClosed_compl.isCompact.exists_isMinOn h c.continuousOn
    exact ⟨q x,lt_of_le_of_ne (a x) (fun e => b (p x e.symm)),fun y k =>
      Classical.byContradiction fun v => not_le_of_gt k (m (show y ∈ Tᶜ from v))⟩
  exact ⟨1,one_pos,fun x _ => Classical.byContradiction fun b => h ⟨x,b⟩⟩

theorem patch_unit (a : U ∈ patch 1 r) (i : Link n) :
    ‖(1:Mat2)-fundamental (U i)‖ < r := by
  rw [norm_sub_rev]
  exact (patch_mem _ _ _).mp a i

theorem uniform_chord {f : Config n → ℝ} (c : Continuous f) (p : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ V U : Config n, U ∈ patch V d → f V - ε ≤ f U := by
  let q := fun z : Config n × Config n => ∑ i, ‖fundamental (z.1 i)-fundamental (z.2 i)‖
  have u : Continuous q := continuous_finset_sum _ fun i _ =>
    ((fundamental_continuous.comp ((continuous_apply i).comp continuous_fst)).sub
    (fundamental_continuous.comp ((continuous_apply i).comp continuous_snd))).norm
  have w : IsOpen {z : Config n × Config n | f z.1 - f z.2 < ε} :=
    isOpen_lt ((c.comp continuous_fst).sub (c.comp continuous_snd)) continuous_const
  have h (z : Config n × Config n) (v : q z = 0) : z ∈ {z | f z.1 - f z.2 < ε} := by
    have t : z.1 = z.2 := by
      funext i
      apply XuGap.ActualSU2HaarU01.mat_injective
      exact sub_eq_zero.mp (norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => norm_nonneg _)).mp v i (Finset.mem_univ _)))
    simpa only [Set.mem_setOf_eq,t,sub_self] using p
  obtain ⟨d,l,m⟩ := near_zero u (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) w h
  refine ⟨d/(Fintype.card (Link n)+1:ℝ),by positivity,?_⟩
  intro V U e
  have k : q (V,U) < d := by
    refine lt_of_le_of_lt (Finset.sum_le_sum (g:=fun _ => d/(Fintype.card (Link n)+1:ℝ)) (fun i _ => ?_)) ?_
    · exact le_trans (norm_sub_rev _ _).le ((patch_mem _ _ _).mp e i).le
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  exact sub_le_comm.mp (show f V - f U < ε from m _ k).le

end ExactContacts.Radial
