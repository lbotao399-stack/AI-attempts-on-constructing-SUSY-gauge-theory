import Paper.Symmetry
import Step08APCutReflectionKernel
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

/-- The literal cut-preserving site reflection on the actual author's lattice. -/
def reflectSite (cut : Lattice N) (μ : Fin 4) (x : Lattice N) : Lattice N :=
  fun i => if i=μ then cutReflectionCoord (cut i) (x i) else x i

theorem reflectSite_involutive (cut : Lattice N) (μ : Fin 4) :
    Function.Involutive (reflectSite cut μ) := by
  intro x
  funext i
  by_cases h : i=μ
  · simp [reflectSite,h,cutReflection_involution]
  · simp [reflectSite,h]

theorem reflectSite_shift (cut : Lattice N) (μ i : Fin 4) (x : Lattice N) :
    reflectSite cut μ (x+unitStep i)=
      if i=μ then reflectSite cut μ x-unitStep i else reflectSite cut μ x+unitStep i := by
  funext j
  by_cases h : i=μ
  · subst i
    by_cases k : j=μ
    · subst j
      simp [reflectSite,unitStep,cutReflectionCoord]
      ring
    · simp [reflectSite,k,unitStep]
  · by_cases k : j=μ
    · subst j
      simp [reflectSite,unitStep,h,Ne.symm h]
    · simp [reflectSite,k,h,unitStep]

/-- The actual gauge link on the reflected lattice: use inverse on the reversed
edge, with the source at the reflected translated endpoint. -/
def reflectGauge (cut : Lattice N) (μ : Fin 4) (U : GaugeField N) : GaugeField N :=
  fun p => if p.2=μ then (U (reflectSite cut μ (p.1+unitStep p.2),p.2))⁻¹
    else U (reflectSite cut μ p.1,p.2)

def reflectComponent (cut : Lattice N) (μ : Fin 4) (p : Component N) : Component N :=
    (reflectSite cut μ p.1,p.2)

theorem reflectComponent_involutive (cut : Lattice N) (μ : Fin 4) :
    Function.Involutive (reflectComponent cut μ) := by
  intro ⟨x,s,a⟩
  simp [reflectComponent,reflectSite_involutive cut μ x]

theorem reflectSite_ap_reverse (cut : Lattice N) (μ : Fin 4) (x : Lattice N) :
    reflectSite cut μ (x+unitStep μ) μ = cut μ ↔ x μ=cut μ := by
  simpa [reflectSite,unitStep] using cutReflection_next_is_cut_iff (cut μ) (x μ)

theorem adjoint_inv_exact (U : SU2) : adjoint U⁻¹=star (adjoint U) := by
  have h : adjoint U*adjoint U⁻¹=1 := by rw [← adjoint_mul,mul_inv_cancel,adjoint_one]
  calc
    _ = star (adjoint U)*(adjoint U*adjoint U⁻¹) := by
      rw [← mul_assoc,mem_unitaryGroup_iff'.mp (adjoint_unitary U),one_mul]
    _ = _ := by rw [h,mul_one]

theorem actual_ap_reflected_hop_forward (cut : Lattice N) (μ i : Fin 4)
    (h : i≠μ) (U : GaugeField N) (p q : Component N) :
    hopping cut (reflectGauge cut μ U) i p q =
      hopping cut U i (reflectComponent cut μ p) (reflectComponent cut μ q) := by
  have he : reflectSite cut μ p.1+unitStep i=reflectSite cut μ q.1 ↔
      p.1+unitStep i=q.1 := by
    have hs := reflectSite_shift cut μ i p.1
    rw [if_neg h] at hs
    rw [← hs]
    exact (reflectSite_involutive cut μ).injective.eq_iff
  have hs : reflectSite cut μ p.1 i=p.1 i := by simp [reflectSite,h]
  simp only [hopping,Matrix.of_apply,reflectComponent,he,hs]
  simp [reflectGauge,h]
  
theorem actual_ap_reflected_hop_reverse (cut : Lattice N) (μ : Fin 4)
    (U : GaugeField N) (p q : Component N) :
    hopping cut (reflectGauge cut μ U) μ p q =
      star (hopping cut U μ) (reflectComponent cut μ p) (reflectComponent cut μ q) := by
  have he : reflectSite cut μ q.1+unitStep μ=reflectSite cut μ p.1 ↔
      p.1+unitStep μ=q.1 := by
    constructor
    · intro h
      have hh : reflectSite cut μ (q.1+unitStep μ)=reflectSite cut μ q.1-unitStep μ := by
        rw [reflectSite_shift,if_pos rfl]
      have hr : reflectSite cut μ (p.1+unitStep μ)=reflectSite cut μ q.1 := by
        rw [reflectSite_shift,if_pos rfl,← h]
        abel
      exact (reflectSite_involutive cut μ).injective hr
    · intro h
      rw [← h,reflectSite_shift,if_pos rfl]
      abel
  rw [Matrix.star_apply]
  unfold hopping
  simp only [Matrix.of_apply,reflectComponent,he]
  by_cases h : p.1 + unitStep μ = q.1
  · rw [if_pos h,if_pos h]
    have hs : reflectSite cut μ q.1 μ=cut μ ↔ p.1 μ=cut μ := by
      rw [← h]
      exact reflectSite_ap_reverse cut μ p.1
    have hg : reflectGauge cut μ U (p.1,μ)=(U (reflectSite cut μ q.1,μ))⁻¹ := by
      simp [reflectGauge,h]
    rw [hg,adjoint_inv_exact,Matrix.star_apply]
    by_cases hc : p.1 μ=cut μ
    · have hr := hs.mpr hc
      by_cases hspin : p.2.1=q.2.1 <;> simp [hc,hr,hspin,Matrix.one_apply,eq_comm]
    · have hr : ¬reflectSite cut μ q.1 μ=cut μ := fun h => hc (hs.mp h)
      by_cases hspin : p.2.1=q.2.1 <;> simp [hc,hr,hspin,Matrix.one_apply,eq_comm]
  · rw [if_neg h,if_neg h]
    simp

#print axioms reflectSite_shift
#print axioms reflectComponent_involutive
#print axioms actual_ap_reflected_hop_forward
#print axioms actual_ap_reflected_hop_reverse
end
end Paper
