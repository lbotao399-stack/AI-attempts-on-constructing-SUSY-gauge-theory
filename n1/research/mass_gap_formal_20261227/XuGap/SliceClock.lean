import XuGap.BandSlope
import XuGap.TimeWaves

/-!
# A bounded clock on a slice of the rescaled spectrum

Extend the generator to the whole Hilbert space by clipping to the
two endpoints. This preserves the generator on the slice and gives
an operator norm derivative of the group on all of H.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

structure SliceClock (j : ℕ) where
  value : FourMomentum → ℝ
  measurable : Measurable value
  bounds : ∀ p, value p ∈ Icc (j:ℝ) (j+1)

def scaledClock (e : GapScale) (j : ℕ) : SliceClock j where
  value p := min ((j:ℝ)+1) (max j (p.1 / (e:ℝ)))
  measurable := measurable_const.min (measurable_const.max (measurable_fst.div_const _))
  bounds p := ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

variable {j : ℕ} (b : SliceClock j)

def SliceClock.symbol (p : FourMomentum) : ℂ := b.value p

theorem SliceClock.cost : BoundedSymbol b.symbol := by
  refine ⟨Complex.continuous_ofReal.measurable.comp b.measurable,j+1,fun p => ?_⟩
  rw [SliceClock.symbol,Complex.norm_real,Real.norm_of_nonneg
    ((Nat.cast_nonneg j).trans (b.bounds p).1)]
  exact (b.bounds p).2

def SliceClock.generator := S.read b.symbol

theorem SliceClock.unit : UnitInterval (b.generator S) j := by
  have h : BoundedSymbol (fun _ => (1 : ℂ)) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  unfold UnitInterval SliceClock.generator
  rw [← S.one,← S.scale _ h,← S.sub b.cost (h.scale _)]
  apply S.cost (b.cost.diff (h.scale _))
  intro p
  rw [mul_one,SliceClock.symbol,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_le]
  constructor <;> linarith [(b.bounds p).1,(b.bounds p).2]

theorem SliceClock.phase_bounded (t : ℝ) :
    BoundedSymbol (fun p => timePhase (b.value p) t) := by
  have h : Continuous (fun x => timePhase x t) := by unfold timePhase; fun_prop
  exact ⟨h.measurable.comp b.measurable,1,fun _ => (timePhase_norm _ _).le⟩

def SliceClock.group (t : ℝ) := S.read (fun p => timePhase (b.value p) t)

theorem SliceClock.origin : b.group S 0 = 1 := by
  simp only [SliceClock.group,timePhase,zero_mul,Complex.ofReal_zero,Complex.exp_zero,S.one]

theorem SliceClock.add (t u : ℝ) : b.group S (t+u) = b.group S t * b.group S u := by
  rw [SliceClock.group,SliceClock.group,SliceClock.group,← S.mul (b.phase_bounded _) (b.phase_bounded _)]
  apply congrArg S.read
  funext p
  rw [timePhase,timePhase,timePhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem SliceClock.derivative :
    HasDerivAt (b.group S) (Complex.I • b.generator S) 0 := by
  let M := (j:ℝ)+1
  apply derivative_quadratic (M := M^2)
  have hc : Continuous (fun t : ℝ => ‖t‖ * M) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (by simp : ‖(0:ℝ)‖ * M < 1))] with t ht
  have h : BoundedSymbol (fun _ => (1 : ℂ)) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  have hb := b.phase_bounded t
  rw [b.origin,← S.one,SliceClock.group,SliceClock.generator,← S.sub hb h,
    ← Complex.coe_smul,← S.scale _ b.cost,← S.scale _ (b.cost.scale _),
    ← S.sub (hb.diff h) ((b.cost.scale _).scale _)]
  apply S.cost ((hb.diff h).diff ((b.cost.scale _).scale _))
  intro p
  apply phase_remainder _ (le_of_lt ht)
  rw [Real.norm_of_nonneg ((Nat.cast_nonneg j).trans (b.bounds p).1)]
  exact (b.bounds p).2

theorem SliceClock.cont : Continuous (b.group S) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := ((b.derivative S).continuousAt.mul (continuousAt_const (y := b.group S t)))
  have hu : Tendsto (fun u => u-t) (𝓝 t) (𝓝 (0:ℝ)) := by
    simpa using (continuous_id.sub (continuous_const (y := t))).tendsto t
  change Tendsto _ _ _
  simpa only [Function.comp_def,← b.add,zero_add,sub_add_cancel] using h.tendsto.comp hu

#print axioms XuGap.SliceClock.cost
#print axioms XuGap.SliceClock.unit
#print axioms XuGap.SliceClock.phase_bounded
#print axioms XuGap.SliceClock.origin
#print axioms XuGap.SliceClock.add
#print axioms XuGap.SliceClock.derivative
#print axioms XuGap.SliceClock.cont

end XuGap
