import Regularity.PhysicalPeriod
import Regularity.Separate

/-!
# Exact localization and off-period separation for one fixed physical pair
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

variable {N : ℕ} {P : ℝ}

variable {t d : ℝ} {φ ψ : Vec → ℝ}

theorem supported_lift (v : 0 < d) (q : fits d f) (h : a ∈ tsupport (periodize d f)) :
    ∃ k : Shift, physicalPoint d (shiftVec (-k) a) ∈ tsupport f := by
  have freq := mem_closure_iff_frequently.mp h
  have b : ∃ k : Shift, dist (shiftVec (-k) a) originCell < 1/2 := by
    by_contra w
    push_neg at w
    apply freq
    filter_upwards [Metric.ball_mem_nhds a (by norm_num : (0:ℝ)<1/4)] with y hy
    have z (k : Shift) : physicalTest d f (shiftVec (-k) y) = 0 := by
      by_contra e
      have t := dist_triangle (shiftVec (-k) a) (shiftVec (-k) y) originCell
      rw [shift_dist,dist_comm a] at t
      linarith [Metric.mem_ball.mp hy,physical_near v q e,w k]
    change ¬ periodize d f y ≠ 0
    simp [periodize,z]
  obtain ⟨k,b⟩ := b
  refine ⟨k,mem_closure_iff.mpr ?_⟩
  intro o u j
  have t : Continuous (fun y => physicalPoint d (shiftVec (-k) y)) :=
    continuous_const.smul ((shifted _).continuous.sub continuous_const)
  have z : ∀ᶠ y in 𝓝 a, physicalPoint d (shiftVec (-k) y) ∈ o ∧
      dist (shiftVec (-k) y) originCell < 1/2 :=
    (t.continuousAt.eventually (u.mem_nhds j)).and
      (((shifted (-k)).continuous.dist continuous_const).continuousAt.eventually (gt_mem_nhds b))
  obtain ⟨y,e,c,g⟩ := (freq.and_eventually z).exists
  refine ⟨_,c,?_⟩
  change periodize d f y ≠ 0 at e
  rw [periodize_eq v q g] at e
  exact e

theorem support_chart (v : 0 < d) (q : fits d f) (h : a ∈ tsupport (periodize d f)) :
    ∃ k : Shift, central (shiftVec (-k) a) ∧ physicalPoint d (shiftVec (-k) a) ∈ tsupport f := by
  obtain ⟨z,h⟩ := supported_lift v q h
  have g := central_embedding (q _ h)
  rw [recover_cell v] at g
  exact ⟨z,g,h⟩

theorem off_diagonal (v : 0 < d) (q : fits d f) (r : fits d g)
    (w : Disjoint (tsupport f) (tsupport g)) :
    tsupport (periodize d f) ×ˢ tsupport (periodize d g) ⊆ offPeriods := by
  rintro ⟨x,y⟩ ⟨a,b⟩ ⟨z,e⟩
  obtain ⟨k,h,i⟩ := support_chart v q a
  obtain ⟨l,m,j⟩ := support_chart v r b
  have c : shiftVec (-k) x = shiftVec (-l) y := by
    funext s
    have u : (z s:ℝ) = x s - y s := congrFun e s
    have t : ((z s - k s + l s:ℤ):ℝ) = shiftVec (-k) x s - shiftVec (-l) y s := by
      simp only [shiftVec,Pi.neg_apply,Int.cast_sub,Int.cast_add,Int.cast_neg,u]
      ring
    have d₀ := no_crossing (z s - k s + l s) (by rw [t];linarith [h s,m s])
      (by rw [t];linarith [h s,m s])
    rw [d₀,Int.cast_zero] at t
    exact sub_eq_zero.mp t.symm
  rw [c] at i
  exact Set.disjoint_left.mp w i j

#print axioms XuGap.MagneticGrid.Regularity.supported_lift
#print axioms XuGap.MagneticGrid.Regularity.support_chart
#print axioms XuGap.MagneticGrid.Regularity.off_diagonal

end XuGap.MagneticGrid.Regularity
