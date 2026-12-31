import ChargeLimit.BoostPath
import ChargeLimit.TubeRecover
import ChargeLimit.BoundaryRead

/-! The quarter-turn configurations determine a tube-holomorphic
function. Continue just coordinate 2, using ordered Euclidean
time as the strict margin. -/
noncomputable section
open Paper Complex Filter
open scoped Topology
namespace ChargeLimit.Wedge
open Ordered
variable {k : ℕ}

def axis (x : Points k) (z : ℂ) : ComplexPoints k :=
  fun i μ => if μ = 2 then z*x i 2 else euclidean x i μ

def preimagePoint (x : Points k) (t : ℝ) : Points k :=
  fun i => WithLp.toLp 2 ![x i 0,x i 1,x i 3,-t * x i 2]

lemma preimage_continuous (x : Points k) : Continuous (preimagePoint x) := by
  apply continuous_pi
  intro i
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    (f:=fun t : ℝ => ![x i 0,x i 1,x i 3,-t * x i 2]) ?_
  apply continuous_pi
  intro μ
  fin_cases μ <;> simp <;> fun_prop

lemma preimage_initial {x : Points k} (hx : x ∈ chamber k) :
    preimagePoint x 0 ∈ region k true := by
  intro i j hij
  simpa [preimagePoint,way] using hx i j hij

lemma preimage_turn (x : Points k) (t : ℝ) :
    turn true (preimagePoint x t) = axis x ((t:ℂ)*I) := by
  funext i μ
  fin_cases μ <;> simp [turn,move,motion,shifted,preimagePoint,axis,euclidean,
    cosh_quarter,sinh_quarter,way]
  ring

lemma axis_diff (x : Points k) : Differentiable ℂ (axis x) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro μ
  unfold axis
  split <;> fun_prop

lemma axis_end (x : Points k) : axis x 1 = euclidean x := by
  funext i μ
  by_cases h : μ = 2 <;> simp [axis,h,euclidean]

lemma axis_inside {x : Points k} (hx : x ∈ chamber k) :
    Set.MapsTo (axis x) (segment ℝ 0 1) (tube k) := by
  rintro _ ⟨u,v,_,_,_,rfl⟩ i j hij
  have h (μ : Fin 4) :
      (axis x (u • 0 + v • 1) i μ - axis x (u • 0 + v • 1) j μ).im =
        (euclidean x i μ - euclidean x j μ).im := by
    by_cases hm : μ = 2 <;> simp [axis,hm,euclidean,Complex.real_smul]
  simp only [h]
  exact (chamber_iff _).mp hx i j hij

variable {F G : ComplexPoints k → ℂ} {x : Points k}

lemma axis_analytic (hF : DifferentiableOn ℂ F (tube k)) (hx : x ∈ chamber k) :
    AnalyticOnNhd ℂ (F ∘ axis x) (segment ℝ 0 1) := by
  have ho := (tube_open k).preimage (axis_diff x).continuous
  have hd : DifferentiableOn ℂ (F ∘ axis x) (axis x ⁻¹' tube k) :=
    hF.comp (axis_diff x).differentiableOn (fun _ h => h)
  exact fun _ hz => hd.analyticOnNhd ho _ (axis_inside hx hz)

lemma euclidean_agree (hF : DifferentiableOn ℂ F (tube k))
    (hG : DifferentiableOn ℂ G (tube k))
    (he : ∀ y ∈ region k true, F (turn true y) = G (turn true y)) (hx : x ∈ chamber k) :
    F (euclidean x) = G (euclidean x) := by
  have ht : Tendsto (fun n => (node n:ℂ)*I) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using nodes_tend.mul_const I,
      Eventually.of_forall fun n => ?_⟩
    exact mul_ne_zero (ofReal_ne_zero.mpr (node_pos n).ne') I_ne_zero
  have hc := ((preimage_continuous x).tendsto 0).comp
    (node_tendsto.mono_right nhdsWithin_le_nhds)
  have h : ∃ᶠ z in 𝓝[≠] (0:ℂ), (F ∘ axis x) z = (G ∘ axis x) z := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [hc.eventually ((region_open _ _).mem_nhds (preimage_initial hx))]
      with n hn
    simp only [Function.comp_apply,← preimage_turn]
    exact he _ hn
  have hu := (axis_analytic hF hx).eqOn_of_preconnected_of_frequently_eq
    (axis_analytic hG hx) (convex_segment _ _).isPreconnected
    (left_mem_segment ℝ 0 1) h (right_mem_segment ℝ 0 1)
  simpa only [Function.comp_apply,axis_end] using hu

theorem unique (hF : DifferentiableOn ℂ F (tube k)) (hG : DifferentiableOn ℂ G (tube k))
    (he : ∀ y ∈ region k true, F (turn true y) = G (turn true y)) : Set.EqOn F G (tube k) :=
  fun _ hz => (throughTube_eq hF (E:=F ∘ euclidean) (fun _ _ => rfl) hz).symm.trans
    (throughTube_eq hG (fun _ hx => euclidean_agree hF hG he hx) hz)

end ChargeLimit.Wedge
