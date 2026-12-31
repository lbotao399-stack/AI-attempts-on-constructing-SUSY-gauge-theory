import ChargeLimit.PushWeight

/-! Support is pointwise in V. All density-weighted values and both first
derivatives vanish on a zero fiber, including the separately inserted force. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (w : Weight N) (e : Edge N) (a : Fin 3)
variable {O A : Mark N} {V : GaugeField N}

def mass (V : GaugeField N) :=
  ∫ H, w.density (fill false H V) ∂gaugeMeasure (N*2)

theorem mass_iff (V : GaugeField N) :
    0 < mass w V ↔ ∃ U, fermionLinks U = V ∧ 0 < w.density U := by
  constructor
  · intro h
    by_contra! hz
    have h0 (H : GaugeField (N*2)) : w.density (fill false H V) = 0 :=
      le_antisymm (hz _ (links false H V)) (w.nonneg _)
    simp [mass,h0] at h
  rintro ⟨U,rfl,hU⟩
  have c : Continuous (fun H => w.density (fill false H (fermionLinks U))) :=
    w.continuous.comp (section_cont false _)
  have hi := c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ:=gaugeMeasure (N*2))
  rw [mass,integral_pos_iff_support_of_nonneg (fun _ => w.nonneg _) hi]
  refine Measure.measure_pos_of_mem_nhds (x:=U) _ ?_
  have h : 0 < w.density (fill false U (fermionLinks U)) := by rwa [recover]
  exact (c.continuousAt.eventually (lt_mem_nhds h)).mono fun _ => ne_of_gt

variable {w}

theorem regular (h : mass w V ≠ 0) : Regular V := by
  have hn : 0 ≤ mass w V := integral_nonneg fun _ => w.nonneg _
  obtain ⟨U,rfl,hu⟩ := (mass_iff w V).mp (lt_of_le_of_ne hn (Ne.symm h))
  exact w.regular U hu.ne'

lemma empty (h : mass w V = 0) {U : GaugeField (N*2)} (hu : fermionLinks U = V) :
    w.density U = 0 := by
  refine le_antisymm (not_lt.mp fun k => ?_) (w.nonneg _)
  exact h.not_gt ((mass_iff w V).mpr ⟨U,hu,k⟩)

lemma absent (h : mass w V = 0) (O : Mark N) : W w O V = 0 := by
  have hz (H : GaugeField (N*2)) : weight w O (fill false H V) = 0 := by
    simp [weight,empty h (links false H V)]
  simp [W,mean,sumHaar,hz]

theorem zero_force (h : mass w V = 0) (O : Mark N) : P r cut w e a O V = 0 :=
  absent h (fun U => gaussianOn (pairForm cut U) * (O U * Equation.force r cut w e a U))

theorem zero_hit (hw : Smooth fun U => (w.density U : ℂ)) (h : mass w V = 0)
    (O : Mark N) : D r w e a O V = 0 := by
  have hz (H : GaugeField (N*2)) : hit r w e a O (fill false H V) = 0 := by
    simp [hit,weight_zero r e a hw (empty h (links false H V))]
  simp [D,mean,sumHaar,hz]

theorem flat (hw : Smooth fun U => (w.density U : ℂ)) (h : mass w V = 0)
    (ho : Smooth O) :
    Slope (fun t => W w O (turn r e a t V)) 0 ∧
    Slope (fun t => F cut w O (turn r e a t V)) 0 := by
  constructor
  · simpa only [zero_hit r e a hw h,absent h,add_zero] using product r e a hw ho V
  simpa only [absent h,mul_zero,zero_force r cut e a h,add_zero] using coarse_deriv r cut e a hw ho V

end ChargeLimit.Push
