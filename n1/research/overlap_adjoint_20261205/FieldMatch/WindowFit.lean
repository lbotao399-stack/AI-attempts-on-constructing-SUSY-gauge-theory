import WindowLift
import WilsonRegular

/-!
# A distance with no prescribed coefficients on one increasing sharp band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N a : ℝ} {m b n : ℕ}

variable {X : ℝ → ℝ → H →L[ℂ] H} {O : Fin n → ℝ → H →L[ℂ] H}

def windowColumns (Ω : H) (O : Fin n → ℝ → H →L[ℂ] H) (d : ℝ) (u : Fin n → ℂ) : H :=
  (∑ i, u i • O i d) Ω

def windowDistance (Ω : H) (X : ℝ → ℝ → H →L[ℂ] H) (O : Fin n → ℝ → H →L[ℂ] H) : Prop :=
  ∃ a p C : ℝ, 0 < a ∧ 0 < p ∧ 0 ≤ C ∧ ∀ᶠ t in atTop,
    Metric.infDist (X t (Real.exp (a*t)) Ω)
      (Set.range (windowColumns Ω O (Real.exp (a*t)))) ≤ C * Real.exp (-p*t)

omit [CompleteSpace H] in
theorem window_fit (Ω : H) (X : ℝ → ℝ → H →L[ℂ] H) (O : Fin n → ℝ → H →L[ℂ] H) :
    windowDistance Ω X O ↔ ∃ (u : Fin n → ℝ → ℂ) (a p C : ℝ), 0 < a ∧ 0 < p ∧ 0 ≤ C ∧
      windowVacuum Ω (X - wilsonTerms u O) a p C := by
  constructor
  · rintro ⟨a,p,C,ha,hp,hC,h⟩
    have ex : ∀ᶠ t in atTop, ∃ x : Fin n → ℂ,
        ‖X t (Real.exp (a*t)) Ω - windowColumns Ω O (Real.exp (a*t)) x‖ ≤
          (C+1)*Real.exp (-p*t) := by
      filter_upwards [h] with t ht
      have h' : C * Real.exp (-p*t) < (C+1)*Real.exp (-p*t) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (Real.exp_pos _)
      obtain ⟨_,⟨u,rfl⟩,hu⟩ :=
        (Metric.infDist_lt_iff (Set.range_nonempty _)).mp (ht.trans_lt h')
      rw [dist_eq_norm] at hu
      exact ⟨u,hu.le⟩
    obtain ⟨T,hT⟩ := eventually_atTop.mp ex
    choose! x hx using hT
    refine ⟨fun i t => x t i,a,p,C+1,ha,hp,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop T] with t ht
    exact hx t ht
  rintro ⟨u,a,p,C,ha,hp,hC,h⟩
  refine ⟨a,p,C,ha,hp,hC,?_⟩
  filter_upwards [h] with t ht
  refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self (fun i => u i t))).trans ?_
  rw [dist_eq_norm]
  exact ht

theorem window_of_distance (hg : S.cut 0 Ω = Ω) (hx : heatCompatible S X)
    (ho : ∀ i, heatCompatible S (fun _ => O i))
    (h : wilsonDistance S Ω X O) : windowDistance Ω X O := by
  obtain ⟨u,C,p,hC,hp,hb⟩ := wilson_distance_fit hg hx ho h
  exact (window_fit Ω X O).mpr ⟨u,1/2,p,Real.exp 1*C,by norm_num,hp,by positivity,
    window_of_heat hg (wilson_diff_compatible hx ho u) hb⟩

omit [CompleteSpace H] in
theorem window_of_control (hp : 0 < p) (h : heatControl S R p b) (Ω : H) :
    ∃ a q C : ℝ, 0 < a ∧ 0 < q ∧ 0 ≤ C ∧ windowVacuum Ω R a q C := by
  let a := p / ((b:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have eq : a * ((b:ℝ)+1) = p := div_mul_cancel₀ _ (by positivity)
  refine ⟨a,a,2*‖Ω‖,ha,ha,by positivity,?_⟩
  filter_upwards [h.1,eventually_ge_atTop 0] with t ht ht'
  have he : 1 ≤ Real.exp (a*t) := Real.one_le_exp_iff.mpr (by positivity)
  refine ((R t _).le_opNorm Ω).trans
    ((mul_le_mul_of_nonneg_right (ht.1 _ he) (norm_nonneg Ω)).trans_eq ?_)
  rw [← Real.exp_nat_mul,mul_assoc (2:ℝ),← Real.exp_add,
    show -p*t+(b:ℝ)*(a*t) = -a*t by rw [← eq]; ring]
  ring

#print axioms XuGap.EnergyUnits.window_fit
#print axioms XuGap.EnergyUnits.window_of_distance
#print axioms XuGap.EnergyUnits.window_of_control

end EnergyUnits
end XuGap
