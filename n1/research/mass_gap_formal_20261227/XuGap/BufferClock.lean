import XuGap.BufferLog

/-!
# Every closed subspace stable under one Euclidean step is stable under real time

The clock is obtained by a strong limit, including arbitrarily large energies.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {D : Submodule ℂ H} {f g : FourMomentum → ℂ}

theorem StableMap.stable_time (a : StableMap D S.buffer) (hd : IsClosed (D : Set H))
    (t : ℝ) : StableMap D (S.U (t,0)) := by
  let u (n : ℕ) (x : ℝ) := timePhase 1 (t * bufferEnergy n x)
  have hc (n : ℕ) : Continuous (u n) :=
    (timePhase_cont 1).comp (continuous_const.mul (bufferEnergy_cont n))
  let wave (p : FourMomentum) := timePhase 1 (t * max p.1 0)
  have h : BoundedSymbol wave :=
    ⟨((timePhase_cont 1).comp (by fun_prop :
      Continuous (fun p : FourMomentum => t * max p.1 0))).measurable,
       1,fun _ => (timePhase_norm _ _).le⟩
  have e : S.U (t,0) = S.read wave := by
    apply S.congr (translationWave_bounded _) h
    intro p hp
    simp [translationWave,wave,max_eq_left ((norm_nonneg _).trans hp)]
  rw [e]
  suffices StableSymbol S D wave from this.2
  refine StableSymbol.limit hd (fun n => a.complex_calculus hd (hc n)) h (C := 1+1) ?_ ?_
  · intro n p
    exact (norm_sub_le _ _).trans (add_le_add (timePhase_norm _ _).le (timePhase_norm _ _).le)
  intro p
  refine (tendsto_const_nhds (x := wave p)).congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (max p.1 0))] with n hn
  simp [wave,u,bufferEnergy_value,min_eq_left hn]

theorem StableMap.buffer_orthogonal (a : StableMap D S.buffer) :
    StableMap Dᗮ S.buffer := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have h := S.starLaw bufferSymbol_bounded y x
  simp only [bufferSymbol,Complex.star_def,Complex.conj_ofReal] at h
  exact h.symm.trans (hx _ (a y hy))

#print axioms XuGap.StableMap.stable_time
#print axioms XuGap.StableMap.buffer_orthogonal

end XuGap
