import HeatLimit

/-!
# Two one-sided real comparisons suffice for the reflected subtraction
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

variable {U V : ℝ → ℝ → H →L[ℂ] H} {B : ℝ → ℝ} {C p : ℝ}

def heatNested (S : JointSpectrum H) (Ω : H) (U V : ℝ → ℝ → H →L[ℂ] H)
    (B : ℝ → ℝ) : Prop :=
  ∀ᶠ t in atTop, ∃ a b : ℝ, a ≤ B t ∧ -B t ≤ b ∧
    Tendsto (fun K => ‖heatVector S Ω U t K‖^2 - ‖heatVector S Ω V t K‖^2)
      atTop (𝓝 a) ∧
    Tendsto (fun K => (⟪heatVector S Ω U t K,heatVector S Ω V t K⟫_ℂ).re -
      ‖heatVector S Ω V t K‖^2) atTop (𝓝 b)

omit [CompleteSpace H] in
theorem heat_gram (S : JointSpectrum H) (Ω : H) (U V : ℝ → ℝ → H →L[ℂ] H) (t K : ℝ) :
    ‖heatVector S Ω (U - V) t K‖^2 =
      (‖heatVector S Ω U t K‖^2 - ‖heatVector S Ω V t K‖^2) -
        2 * ((⟪heatVector S Ω U t K,heatVector S Ω V t K⟫_ℂ).re -
          ‖heatVector S Ω V t K‖^2) := by
  have eq : heatVector S Ω (U - V) t K = heatVector S Ω U t K - heatVector S Ω V t K := by
    simp only [heatVector,Pi.sub_apply,ContinuousLinearMap.sub_apply,map_sub]
  rw [eq,norm_sub_sq (𝕜 := ℂ)]
  change _ - 2 * Complex.re _ + _ = _
  ring

theorem heat_of_nested (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S (U - V))
    (h : heatNested S Ω U V B) (hn : 0 ≤ C)
    (scale : ∀ᶠ t in atTop, 3*B t ≤ (C * Real.exp (-p*t))^2) :
    heatBound S Ω (U - V) C p := by
  filter_upwards [h,scale,eventually_ge_atTop 0] with t ht hB ht₀
  obtain ⟨a,b,ha,hb,x,y⟩ := ht
  have lim : Tendsto (fun K => ‖heatVector S Ω (U - V) t K‖^2) atTop (𝓝 (a-2*b)) := by
    refine (x.sub (y.const_mul 2)).congr' ?_
    filter_upwards with K
    exact (heat_gram S Ω U V t K).symm
  obtain ⟨v,hv,ev⟩ := heat_vector_limit (heatVector S Ω (U - V) t)
    (fun _ _ hd hk => heat_vector_cut hg hc ht₀ hd hk) lim
  refine ⟨v,?_,fun d hd => ev d (zero_lt_one.trans_le hd)⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  linarith

#print axioms XuGap.EnergyUnits.heat_gram
#print axioms XuGap.EnergyUnits.heat_of_nested

end EnergyUnits
end XuGap
