import ExactContacts.EvenComparison

/-!
# One radius and one onset for all even sides

The resolution and projection estimates use the same tolerance
for both test functions. No period or coupling enters this choice.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

variable {h k : C(UnitBox,ℝ)} {ε ρ : ℝ}

structure Accurate (s : Selection) (h k : C(UnitBox,ℝ)) (ε ρ : ℝ) (n : ℕ) : Prop where
  size : EvenTime s (meshCost (chartPrice s) ρ n) n
  doubled : gridRange s (n*2)
  margin : (chartPrice s+4*ρ*n)*(n:ℝ)⁻¹^2 ≤ 1/960
  pair : ∃ δ : ℝ, 7*δ < 1 ∧ pairError δ (max ‖h‖ ‖k‖) (14*δ) < ε ∧
    resolves n h δ ∧ resolves n k δ ∧
      doubledRate s (meshCost (chartPrice s) ρ n)*(n:ℝ)⁻¹ ≤ δ

theorem even_accuracy (s : Selection) (h k : C(UnitBox,ℝ)) (p : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, Even n → Accurate s h k ε (M:ℝ)⁻¹ n := by
  obtain ⟨t,a,b,g⟩ := choose_read_error (max ‖h‖ ‖k‖) p
  obtain ⟨M,m,d,u⟩ := choose_ball_radius s (by positivity : 0 < t/4)
  obtain ⟨N,y⟩ := small_lift (M:ℝ)⁻¹ (chartPrice s)
  have v := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul
    (doubledRate s (fineCost*uniform_color.choose*chartPrice s))
  rw [mul_zero] at v
  refine ⟨M,m,?_⟩
  filter_upwards [even_onset s d,doubled_onset s,eventually_ge_atTop N,
    resolves_late h a,resolves_late k a,eventually_gt_atTop 0,
    v.eventually (gt_mem_nhds (half_pos a))] with n early j q h₀ k₀ e r₀
  intro even
  haveI : NeZero n := ⟨e.ne'⟩
  refine ⟨early even,j even,y n q,t,b,g,h₀,k₀,?_⟩
  rw [doubled_cost s _ _ (chart_positive _).le d.1.le]
  change doubledRate s (fineCost*uniform_color.choose*chartPrice s)*(n:ℝ)⁻¹ < t/2 at r₀
  linarith only [r₀,u]

theorem Accurate.frame (t : Accurate s h k ε ρ n) {F : Op n}
    (a : ColumnControl s |2*meshCost (chartPrice s) ρ n+s.D| F)
    {x y : CellSpace} (f : FixedLines s x y) :
    ∃ u v, PairedRead F u v ∧ ‖modeRead h k u v-continuumPair h k x y‖ < ε := by
  obtain ⟨δ,r,w,h₀,k₀,p₀⟩ := t.pair
  have b := double_projection t.doubled a
  obtain ⟨u,v,c⟩ := frame_control f.left f.right f.un f.vn f.uv f.uj a (b.trans p₀) r
  exact ⟨u,v,⟨c.left,c.right,c.un,c.vn,c.uv,c.uj⟩,
    (frame_pair_error h₀ k₀ (le_max_left _ _) (le_max_right _ _) f.un f.vn c).trans_lt w⟩

end ExactContacts.Marked
