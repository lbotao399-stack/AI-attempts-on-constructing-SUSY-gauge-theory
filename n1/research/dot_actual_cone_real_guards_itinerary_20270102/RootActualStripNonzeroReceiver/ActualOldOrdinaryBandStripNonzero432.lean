import ActualOldOrdinaryBandStripSchwarz432
import ActualOldOrdinaryVariableBandGraphBlocks432
/-! Dimension-independent actual centered strip nonvanishing
receiver for the literal variable occupied denominator Hden.
Uniform analytic norm cap B on fixed original box and real
away-origin quadratic lower imply uniform smaller strip.
Real P and analytic primitive still exact actual hypotheses.
No principal Ω+K denominator inversion through zero. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set Metric Complex
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryBandStripWideBall432(w:ℝ)(hw:0<w)(x:Fin 4→ℝ)
    (hx:∀i,|x i|≤Real.pi+w/2):
    ball (actualHistoryRealEmbed432 x) (w/2)⊆actualHistoryComplexBox432 w:=by
  intro z hz
  change ∀i,|(z i).re|<Real.pi+w ∧ |(z i).im|<w
  have hzN:‖z-actualHistoryRealEmbed432 x‖<w/2:=by simpa [Metric.mem_ball,dist_eq_norm] using hz
  intro i
  have hi:‖z i-(x i:ℂ)‖<w/2:=lt_of_le_of_lt (norm_le_pi_norm (z-actualHistoryRealEmbed432 x) i) hzN
  have hR:|(z i).re-x i|<w/2:=lt_of_le_of_lt (by
    simpa using Complex.abs_re_le_norm (z i-(x i:ℂ))) hi
  have hI:|(z i).im|<w/2:=lt_of_le_of_lt (by
    simpa using Complex.abs_im_le_norm (z i-(x i:ℂ))) hi
  refine ⟨?_,by linarith⟩
  calc
    |(z i).re|=|((z i).re-x i)+x i|:=by congr 1;ring
    _≤|(z i).re-x i|+|x i|:=abs_add_le _ _
    _<Real.pi+w:=by linarith [hx i]

theorem actualOldOrdinaryBandStripWideSchwarz432(F:HistMomentum→ℂ)(w B:ℝ)
    (hw:0<w)(hB0:0≤B)(hA:DifferentiableOn ℂ F (actualHistoryComplexBox432 w))
    (hB:∀z∈actualHistoryComplexBox432 w,‖F z‖≤B)
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi+w/2)(z:HistMomentum)
    (hz:‖z-actualHistoryRealEmbed432 x‖<w/2):
    ‖F z-F (actualHistoryRealEmbed432 x)‖≤(4*B/w)*‖z-actualHistoryRealEmbed432 x‖:=by
  let c:=actualHistoryRealEmbed432 x
  have hsub:=actualOldOrdinaryBandStripWideBall432 w hw x hx
  have hd:DifferentiableOn ℂ F (ball c (w/2)):=hA.mono hsub
  have hc:c∈ball c (w/2):=Metric.mem_ball_self (by positivity)
  have hm:MapsTo F (ball c (w/2)) (closedBall (F c) (2*B)):=by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm]
    calc
      _≤‖F z‖+‖F c‖:=norm_sub_le _ _
      _≤B+B:=add_le_add (hB z (hsub hz)) (hB c (hsub hc))
      _=2*B:=by ring
  have h:=Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (show z∈ball c (w/2) by simpa [Metric.mem_ball,dist_eq_norm,c] using hz)
  rw [dist_eq_norm,dist_eq_norm] at h
  simpa [c,show 2*B/(w/2)=4*B/w by ring] using h

/-- Generic actual strip shape, on actual centered variables and
uniform analytic family. Real quadratic lower comes from same
Hden=D(1+v.v), actual original Ω+K lower and real v. -/
theorem actualOldOrdinaryBandStripUniformLowerExplicit432(F:HistMomentum→ℂ)(w B c:ℝ)
    (hw:0<w)(hB0:0≤B)(hc:0<c)
    (hA:DifferentiableOn ℂ F (actualHistoryComplexBox432 w))
    (hB:∀z∈actualHistoryComplexBox432 w,‖F z‖≤B)
    (h0:F 0=2)
    (hReal:∀x:Fin 4→ℝ,(∀i,|x i|≤Real.pi+w/2)→
      c*‖actualHistoryRealEmbed432 x‖^2≤‖F (actualHistoryRealEmbed432 x)‖):
    let R:=min (w/4) (w/(8*(1+B)))
    let d:=min 1 (c*R^2)
    let η:=min (w/4) (d*w/(8*(1+B)))
    0<η ∧ η≤w/4 ∧ 0<d/2 ∧
      ∀p∈actualHistoryComplexBox432 η,d/2≤‖F p‖:=by
  intro R d η
  have hR:0<R:=lt_min (by positivity) (by positivity)
  have hd:0<d:=lt_min (by norm_num) (by positivity)
  have hη:0<η:=lt_min (by positivity) (by positivity)
  have hRw:R≤w/4:=min_le_left _ _
  have hηw:η≤w/4:=min_le_left _ _
  have hRsmall:(4*B/w)*R≤1/2:=by
    have h0:=mul_le_mul_of_nonneg_left (min_le_right (w/4) (w/(8*(1+B)))) (show 0≤4*B/w by positivity)
    dsimp [R] at *
    calc
      _≤4*B/w*(w/(8*(1+B))):=h0
      _=B/(2*(1+B)):=by field_simp [hw.ne'] <;> ring
      _≤1/2:=by rw [div_le_iff₀ (by positivity)];linarith
  have hηsmall:(4*B/w)*η≤d/2:=by
    have h0:=mul_le_mul_of_nonneg_left (min_le_right (w/4) (d*w/(8*(1+B)))) (show 0≤4*B/w by positivity)
    dsimp [η] at *
    calc
      _≤4*B/w*(d*w/(8*(1+B))):=h0
      _=B*d/(2*(1+B)):=by field_simp [hw.ne'] <;> ring
      _≤d/2:=by rw [div_le_iff₀ (by positivity)];nlinarith
  have hRe:∀x:Fin 4→ℝ,(∀i,|x i|≤Real.pi+w/2)→d≤‖F (actualHistoryRealEmbed432 x)‖:=by
    intro x hx
    by_cases h:‖actualHistoryRealEmbed432 x‖≤R
    · have hr:‖actualHistoryRealEmbed432 x-actualHistoryRealEmbed432 0‖<w/2:=by
        have hz:actualHistoryRealEmbed432 0=0:=by funext i;simp [actualHistoryRealEmbed432]
        rw [hz,sub_zero];linarith
      have hh:=actualOldOrdinaryBandStripWideSchwarz432 F w B hw hB0 hA hB 0
        (fun i=>by simp; positivity) (actualHistoryRealEmbed432 x) hr
      have hz:actualHistoryRealEmbed432 0=0:=by funext i;simp [actualHistoryRealEmbed432]
      rw [hz,h0,sub_zero] at hh
      have hhalf:‖F (actualHistoryRealEmbed432 x)-2‖≤1/2:=hh.trans
        ((mul_le_mul_of_nonneg_left h (by positivity)).trans hRsmall)
      have htwo:‖(2:ℂ)‖≤‖F (actualHistoryRealEmbed432 x)‖+
          ‖F (actualHistoryRealEmbed432 x)-2‖:=by
        simpa [norm_sub_rev] using norm_sub_le (F (actualHistoryRealEmbed432 x)) (F (actualHistoryRealEmbed432 x)-2)
      norm_num at htwo
      exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 2) hc.le).trans (hReal x hx))
  refine ⟨hη,hηw,by positivity,?_⟩
  intro p hp
  let x:=fun i:Fin 4=>(p i).re
  have hx:∀i,|x i|≤Real.pi+w/2:=by
    intro i
    have h:|(p i).re|<Real.pi+η:=(hp i).1
    dsimp [x];linarith
  have hpdist:‖p-actualHistoryRealEmbed432 x‖≤η:=by
    rw [pi_norm_le_iff_of_nonneg hη.le]
    intro i
    have he:p i-(x i:ℂ)=((p i).im:ℂ)*Complex.I:=by
      apply Complex.ext <;> simp [x]
    change ‖p i-(x i:ℂ)‖≤η
    rw [he,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    exact (hp i).2.le
  have hdsub:‖p-actualHistoryRealEmbed432 x‖<w/2:=by linarith
  have hh:=actualOldOrdinaryBandStripWideSchwarz432 F w B hw hB0 hA hB x hx p hdsub
  have hhalf:‖F p-F (actualHistoryRealEmbed432 x)‖≤d/2:=hh.trans
    ((mul_le_mul_of_nonneg_left hpdist (by positivity)).trans hηsmall)
  have htr:‖F (actualHistoryRealEmbed432 x)‖≤‖F p‖+‖F p-F (actualHistoryRealEmbed432 x)‖:=by
    simpa [norm_sub_rev] using norm_sub_le (F p) (F p-F (actualHistoryRealEmbed432 x))
  linarith [hRe x hx]

/-- Compatibility existential view of the explicit width, which depends only on w,B,c. -/
theorem actualOldOrdinaryBandStripUniformLower432(F:HistMomentum→ℂ)(w B c:ℝ)
    (hw:0<w)(hB0:0≤B)(hc:0<c)
    (hA:DifferentiableOn ℂ F (actualHistoryComplexBox432 w))
    (hB:∀z∈actualHistoryComplexBox432 w,‖F z‖≤B)
    (h0:F 0=2)
    (hReal:∀x:Fin 4→ℝ,(∀i,|x i|≤Real.pi+w/2)→
      c*‖actualHistoryRealEmbed432 x‖^2≤‖F (actualHistoryRealEmbed432 x)‖):
    ∃(η δ:ℝ),0<η ∧ η≤w/4 ∧ 0<δ ∧
      ∀p∈actualHistoryComplexBox432 η,δ≤‖F p‖:=by
  let R:=min (w/4) (w/(8*(1+B)))
  let d:=min 1 (c*R^2)
  let η:=min (w/4) (d*w/(8*(1+B)))
  exact ⟨η,d/2,actualOldOrdinaryBandStripUniformLowerExplicit432 F w B c hw hB0 hc hA hB h0 hReal⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryBandStripWideSchwarz432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryBandStripUniformLowerExplicit432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryBandStripUniformLower432
