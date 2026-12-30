import PairedWords.MovingForms
import PairedWords.Schwartz
import PairedWords.Fixed

/-! Uniform bounds on compact translation families from pointwise boundedness on a fixed closed support. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}

theorem slide_add (v w : E4) (f : Test) :
    slide v (shiftT w f) = shiftT (v+w) f := by
  ext x
  change f (x - v - w) = f (x - (v + w))
  rw [sub_add_eq_sub_sub]

theorem shift_comm (v w : E4) (f : Test) :
    shiftT v (shiftT w f) = shiftT w (shiftT v f) := by
  rw [← slide_eq,slide_add,add_comm,← slide_add,slide_eq]

theorem shift_cont (hf : HasCompactSupport f) :
    Continuous (fun v => shiftT v f) := by
  apply continuous_iff_continuousAt.2
  intro v
  have h : Tendsto (fun w : E4 => w - v) (𝓝 v) (𝓝 0) := by
    simpa using ((continuous_id.sub continuous_const : Continuous (fun w : E4 => w - v)).tendsto v)
  have ht := ((slide v).continuous.tendsto f).comp ((translate_limit hf).comp h)
  have e : (slide v) ∘ ((fun w => shiftT w f) ∘ fun w => w-v) =
      fun w => shiftT w f := by
    funext w
    simp only [Function.comp_apply,slide_add,add_sub_cancel]
  rw [e,slide_eq] at ht
  exact ht

theorem support_control (L : ℕ → Test →L[ℂ] ℂ) {K : Set E4} (hK : IsClosed K)
    (h : ∀ f : Test, tsupport f ⊆ K → ∃ C : ℝ, ∀ᶠ N in atTop, ‖L N f‖ ≤ C) :
    ∃ (p : Seminorm ℂ Test) (C : ℝ), Continuous p ∧
      ∀ᶠ N in atTop, ∀ f : Test, tsupport f ⊆ K → ‖L N f‖ ≤ C * p f := by
  let M := fun N => MultilinearMap.ofSubsingleton ℂ Test ℂ (0 : Fin 1) (L N).toLinearMap
  have hb : CommonControl (fun _ => supp K) M :=
    fixed_control (fun _ => supp_closed _) (fun N => (L N).continuous.comp (continuous_apply 0))
      (fun g hg => h (g 0) ((supp_iff hK _).mp (hg 0)))
  obtain ⟨p,C,hp,hm⟩ := hb
  refine ⟨p,C,hp,?_⟩
  filter_upwards [hm] with N hN f hf
  have hn := hN (fun _ => f) (fun _ => (supp_iff hK _).mpr hf)
  rw [Fin.prod_univ_one] at hn
  exact hn

#print axioms PairedWords.slide_add
#print axioms PairedWords.shift_comm
#print axioms PairedWords.shift_cont
#print axioms PairedWords.support_control

end PairedWords
end
