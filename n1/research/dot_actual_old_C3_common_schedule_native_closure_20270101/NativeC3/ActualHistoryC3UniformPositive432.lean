import ActualHistoryC3HarmonicRangeCompletion432
import ActualHistoryC3NearPositive432
import ActualHistoryAliasSineScale432
import ActualHistoryHermitianSpectralBounds432

/-! Uniform genuine C3 spectral lower: harmonic approximation,
uniform entry continuity and actual Hodge away from zero.
Every constant is chosen before the momentum and actual blocking L. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder
def actualHistC3NearRadius432 (m D:ℝ):ℝ:=min 1 (m/(2*(Fintype.card HistThree:ℝ)*(D+1)))
def actualHistC3AwayDelta432 (m D:ℝ):ℝ:=(2/(3*Real.pi))*actualHistC3NearRadius432 m D
def actualHistC3Gamma432 (m C D:ℝ):ℝ:=
  let K:ℝ:=(Fintype.card HistThree:ℝ)*C
  (K+2*K^2/m+m)/(actualHistC3AwayDelta432 m D)^2

theorem actualHistC3NearRadiusPositive432 (m D:ℝ)(hm:0<m)(hD:0≤D):
    0<actualHistC3NearRadius432 m D:=by
  have hc:Fintype.card HistThree=4:=by decide
  unfold actualHistC3NearRadius432
  rw [hc]
  positivity

theorem actualHistC3NearRadiusBudget432 (m D:ℝ)(hm:0<m)(hD:0≤D):
    (Fintype.card HistThree:ℝ)*(D*actualHistC3NearRadius432 m D)≤m/2:=by
  let n:ℝ:=Fintype.card HistThree
  have hn:0<n:=by dsimp [n];norm_num [show Fintype.card HistThree=4 by decide]
  have hr:=actualHistC3NearRadiusPositive432 m D hm hD
  have h:actualHistC3NearRadius432 m D≤m/(2*n*(D+1)):=min_le_right _ _
  have h1:= (le_div_iff₀ (by positivity : 0<2*n*(D+1))).mp h
  change n*(D*actualHistC3NearRadius432 m D)≤m/2
  nlinarith [mul_nonneg hn.le hr.le]

theorem actualHistC3AwayDeltaPositive432 (m D:ℝ)(hm:0<m)(hD:0≤D):
    0<actualHistC3AwayDelta432 m D:=by
  have h:=actualHistC3NearRadiusPositive432 m D hm hD
  unfold actualHistC3AwayDelta432
  positivity

theorem actualHistC3AwayQnorm432 (m D:ℝ)(hm:0<m)(hD:0≤D)
    (p:HistMomentum)(hp:∀i,(p i).im=0∧|(p i).re|≤Real.pi)
    (h:∃i,actualHistC3NearRadius432 m D < |(p i).re|):
    (actualHistC3AwayDelta432 m D)^2≤actualHistQNormSq432 p:=by
  obtain ⟨i,hi⟩:=h
  have hq:=actualHistQScaleLower432 p i (by linarith [(hp i).2,Real.pi_pos]) 0 (by simp [(hp i).1])
  simp only [neg_zero,zero_div,Real.exp_zero,mul_one] at hq
  have hδ:0<actualHistC3AwayDelta432 m D:=actualHistC3AwayDeltaPositive432 m D hm hD
  have hiq:actualHistC3AwayDelta432 m D≤‖histQ p i‖:=by
    unfold actualHistC3AwayDelta432
    exact (mul_le_mul_of_nonneg_left hi.le (by positivity)).trans hq
  have hh:actualHistC3AwayDelta432 m D^2≤‖histQ p i‖^2:=
    pow_le_pow_left₀ hδ.le hiq 2
  exact hh.trans (Finset.single_le_sum (f:=fun a:Fin 4=>‖histQ p a‖^2) (fun a _=>sq_nonneg _) (Finset.mem_univ i))

theorem actualHistC3GammaNonneg432 (m C D:ℝ)(hm:0<m)(hc:0≤C)(hD:0≤D):
    0≤actualHistC3Gamma432 m C D:=by
  have hδ:=actualHistC3AwayDeltaPositive432 m D hm hD
  unfold actualHistC3Gamma432
  positivity

theorem actualHistC3UniformPositiveFromBudgets432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(m C D:ℝ)(hm:0<m)(hc:0≤C)(hD:0≤D)
    (hContinuous:ContinuousAt (actualC3FromDefect F 0) 0)
    (hRange:∀p,(∀i,(p i).im=0∧|(p i).re|≤Real.pi)→∀u:HistTwo→ℂ,
      m*actualHistVecNormSq432 (histDnext 2 p*ᵥu)≤
      actualHistVecQuad432 (actualC3FromDefect F 0 p) (histDnext 2 p*ᵥu))
    (hEntry:∀p,(∀i,(p i).im=0∧|(p i).re|≤Real.pi)→∀i j,‖actualC3FromDefect F 0 p i j‖≤C)
    (hDiff:∀p,(∀i,(p i).im=0∧|(p i).re|≤Real.pi)→
      (∀i,|(p i).re|≤actualHistC3NearRadius432 m D)→∀i j,
      ‖(actualC3FromDefect F 0 p-actualC3FromDefect F 0 0) i j‖≤D*actualHistC3NearRadius432 m D)
    (p:HistMomentum)(hp:∀i,(p i).im=0∧|(p i).re|≤Real.pi):
    (actualC3FromDefect F (actualHistC3Gamma432 m C D) p-((m/2:ℝ):ℂ) • (1:Matrix HistThree HistThree ℂ)).PosSemidef:=by
  let γ:=actualHistC3Gamma432 m C D
  let r:=actualHistC3NearRadius432 m D
  let δ:=actualHistC3AwayDelta432 m D
  have hγ:=actualHistC3GammaNonneg432 m C D hm hc hD
  have hr:=actualHistC3NearRadiusPositive432 m D hm hD
  have hδ:=actualHistC3AwayDeltaPositive432 m D hm hD
  by_cases h:∀i,|(p i).re|≤r
  · have hzero:=actualHistC3HarmonicRangeCompletion432 F m hContinuous (fun q hq _ u=>hRange q hq u)
    exact actualHistC3NearPositive432 F γ m (D*r) hm (mul_nonneg hD hr.le) hγ p
      (fun i=>(hp i).1) hzero (hDiff p hp h) (actualHistC3NearRadiusBudget432 m D hm hD)
  · push_neg at h
    have hgap:=actualHistC3AwayQnorm432 m D hm hD p hp h
    have hq:histQ p≠0:=by
      intro hz
      have hh:actualHistQNormSq432 p=0:=by unfold actualHistQNormSq432; simp [hz]
      rw [hh] at hgap
      exact (not_lt_of_ge hgap) (sq_pos_of_pos hδ)
    exact actualHistC3AwayPositive432 F p (fun i=>(hp i).1) hq m C δ γ hm hc hδ hγ
      hgap (hEntry p hp) (hRange p hp) (actualHistC3GammaChoice432 m ((Fintype.card HistThree:ℝ)*C) δ hm hδ)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3UniformPositiveFromBudgets432
