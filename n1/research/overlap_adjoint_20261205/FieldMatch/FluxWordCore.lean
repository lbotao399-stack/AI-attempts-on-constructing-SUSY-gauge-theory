import FluxHamiltonian

/-!
# A first energy graph core suffices for the measured flux rows
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {v : W →ₗ[ℂ] D} {A B : W →ₗ[ℂ] H}

def wordGraph (s : Sector D) (v : W →ₗ[ℂ] D) : Prop :=
  ∀ x : D, ∃ p : ℕ → W,
    Tendsto (fun n => (v (p n) : H)) atTop (𝓝 (x:H)) ∧
    Tendsto (fun n => (s.energy (v (p n)) : H)) atTop (𝓝 (s.energy x : H))

theorem word_total (h : wordGraph s v) :
    DenseRange (fun w => (v w : H)) := by
  intro x
  refine closure_minimal ?_ isClosed_closure (s.dense x)
  intro u hu
  obtain ⟨p,hp,_⟩ := h ⟨u,hu⟩
  exact mem_closure_of_tendsto hp (Eventually.of_forall fun n => ⟨p n,rfl⟩)

theorem word_ext (h : wordGraph s v) {x y : H}
    (w : ∀ i, ⟪x,(v i:H)⟫_ℂ = ⟪y,(v i:H)⟫_ℂ) : x = y := by
  apply ext_inner_right ℂ
  intro z
  have c : IsClosed {u : H | ⟪x,u⟫_ℂ = ⟪y,u⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  refine closure_minimal ?_ c (word_total h z)
  rintro _ ⟨i,rfl⟩
  exact w i

def fluxBound (s : Sector D) (v : W →ₗ[ℂ] D) (A : W →ₗ[ℂ] H) : Prop :=
  ∀ w, ‖A w‖^2 ≤ 4 * (⟪v w,s.energy (v w)⟫_ℂ).re

theorem flux_control (h : fluxBound s v A) (w : W) :
    ‖A w‖ ≤ ‖v w‖ + ‖s.energy (v w)‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have k := re_inner_le_norm (𝕜 := ℂ) (v w) (s.energy (v w))
  have j := h w
  change (⟪v w,s.energy (v w)⟫_ℂ).re ≤ _ at k
  nlinarith [sq_nonneg (‖v w‖ - ‖s.energy (v w)‖)]

theorem flux_cauchy (h : fluxBound s v A) {p : ℕ → W} {x y : H}
    (a : Tendsto (fun n => (v (p n) : H)) atTop (𝓝 x))
    (b : Tendsto (fun n => (s.energy (v (p n)) : H)) atTop (𝓝 y)) :
    CauchySeq (fun n => A (p n)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨i,hi⟩ := Metric.cauchySeq_iff.mp a.cauchySeq (ε/2) (half_pos he)
  obtain ⟨j,hj⟩ := Metric.cauchySeq_iff.mp b.cauchySeq (ε/2) (half_pos he)
  refine ⟨max i j,fun m hm n hn => ?_⟩
  have c := hi m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have d := hj m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  simp only [dist_eq_norm,← Submodule.coe_sub,Submodule.norm_coe] at c d
  have f := flux_control h (p m - p n)
  rw [map_sub,map_sub,map_sub] at f
  rw [dist_eq_norm]
  exact f.trans_lt ((add_lt_add c d).trans_eq (add_halves ε))

#print axioms XuGap.EnergyUnits.word_total
#print axioms XuGap.EnergyUnits.word_ext
#print axioms XuGap.EnergyUnits.flux_control
#print axioms XuGap.EnergyUnits.flux_cauchy

end EnergyUnits
end XuGap
