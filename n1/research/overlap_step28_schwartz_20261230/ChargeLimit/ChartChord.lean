import ChargeLimit.TurningSupport
import ChargeLimit.PatchIdentity

/-! A nonempty Euclidean patch suffices for comparisons. Along
a chord in the Euclidean slice each time-order constraint is linear,
even after a rotation and a permutation. -/
noncomputable section
open Paper Complex Filter
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction
variable {k : ℕ} {x y : Points k}

lemma chart_chord (θ : ℝ) (σ : Fin k → Fin k) (x y : Points k) (s : ℂ) :
    chartAt θ σ (chord x y s) =
      chord (rotate θ ∘ x ∘ σ) (rotate θ ∘ y ∘ σ) s := by
  rw [chord,chord,← chart_euclidean,← chart_euclidean]
  funext a μ
  fin_cases μ <;> simp [chartAt,Wedge.move,Wedge.motion] <;> ring

def Chords (U : Set (ComplexPoints k)) : Prop :=
  ∀ {x y : Points k}, euclidean x ∈ U → euclidean y ∈ U →
    Set.MapsTo (chord x y) (segment ℝ 0 1) U

lemma tube_chords (k : ℕ) : Chords (tube k) :=
  fun {_ _} hx hy => chord_inside ((chamber_iff _).mpr hx) ((chamber_iff _).mpr hy)

lemma window_chords (θ : ℝ) (σ : Fin k → Fin k) : Chords (window θ σ) := by
  intro x y hx hy s hs
  change chartAt θ σ (chord x y s) ∈ tube k
  rw [chart_chord]
  exact chord_inside ((euclidean_window _ _ _).mp hx) ((euclidean_window _ _ _).mp hy) hs

lemma Chords.inter {U V : Set (ComplexPoints k)} (h : Chords U) (g : Chords V) : Chords (U ∩ V) :=
  fun {_ _} hx hy _ hs => ⟨h hx.1 hy.1 hs,g hx.2 hy.2 hs⟩

lemma chord_identity {U : Set (ComplexPoints k)} (ho : IsOpen U) (hs : Chords U)
    {F G : ComplexPoints k → ℂ} (hf : DifferentiableOn ℂ F U) (hg : DifferentiableOn ℂ G U)
    (hx : euclidean x ∈ U) (he : ∀ᶠ v in 𝓝 x, F (euclidean v) = G (euclidean v))
    (hy : euclidean y ∈ U) : F (euclidean y) = G (euclidean y) := by
  have hd : Differentiable ℂ (chord x y) := by unfold chord; fun_prop
  have ha {H : ComplexPoints k → ℂ} (hh : DifferentiableOn ℂ H U) :
      AnalyticOnNhd ℂ (H ∘ chord x y) (segment ℝ 0 1) :=
    fun _ hz => (hh.comp hd.differentiableOn (Set.mapsTo_preimage _ _)).analyticOnNhd
      (ho.preimage hd.continuous) _ (hs hx hy hz)
  have ht : Tendsto (fun n => (node n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨nodes_tend,Eventually.of_forall fun n => ?_⟩
    exact ofReal_ne_zero.mpr (node_pos n).ne'
  have hv : Tendsto (fun n => x + node n • (y-x)) atTop (𝓝 x) := by
    simpa using (node_tendsto.mono_right nhdsWithin_le_nhds).smul_const (y-x) |>.const_add x
  have hh : ∃ᶠ s in 𝓝[≠] (0:ℂ), (F ∘ chord x y) s = (G ∘ chord x y) s := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [hv.eventually he] with n hn
    simp only [Function.comp_apply,chord_real,hn]
  have hu := (ha hf).eqOn_of_preconnected_of_frequently_eq (ha hg)
    (convex_segment _ _).isPreconnected (left_mem_segment ℝ 0 1) hh (right_mem_segment ℝ 0 1)
  simpa [chord] using hu

end ChargeLimit.Rotation
