import ChargeLimit.PlaquetteForm
import ChargeLimit.HaarMean

/-! The retained density lets us excite one plaquette at a single
site while leaving every other retained coordinate at the identity. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

def turnOne (p : Square N) (t : ℝ) : Retained N :=
  (1,fun q => if q = p then arc 0 t else 1)

lemma turnOne_cont (p : Square N) : Continuous (turnOne p) := by
  refine continuous_const.prodMk (continuous_pi fun q => ?_)
  by_cases h : q = p
  · simp only [if_pos h]
    exact arc_continuous _
  simp only [if_neg h]
  exact continuous_const

lemma turnOne_zero (p : Square N) : turnOne p 0 = 1 := by
  refine Prod.ext ?_ ?_
  · rfl
  funext q
  simp [turnOne,arc_zero]

theorem isolate (p : Square N) (t : ℝ) (v : Square N → ℝ) :
    vector v (p.1,0) (turnOne p t) = v p * Real.sin t := by
  rw [vector,Finset.sum_eq_single p]
  · simp [row,flux,turnOne,component_arc]
  · intro q _ hq
    by_cases h : q.1 = p.1 <;> simp [row,flux,turnOne,h,hq,component_one]
  exact fun h => absurd (Finset.mem_univ p) h

lemma power_near {v : Square N → ℝ} (hv : v ≠ 0) (S : Set (Retained N)) (hS : S ∈ 𝓝 1) :
    ∃ X ∈ S, 0 < power v X := by
  obtain ⟨p,hp⟩ : ∃ p, v p ≠ 0 := not_forall.mp (fun h => hv (funext h))
  have he : ∀ᶠ t in 𝓝 (0:ℝ), turnOne p t ∈ S := (turnOne_cont p).continuousAt (x:=0)
    (show S ∈ 𝓝 (turnOne p 0) by rwa [turnOne_zero])
  obtain ⟨t,ht,h₀,hπ⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds)) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), turnOne p t ∈ S ∧ t ∈ Set.Ioi (0:ℝ) ∧ t < Real.pi).exists
  refine ⟨_,ht,Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨(p.1,0),Finset.mem_univ _,?_⟩⟩
  rw [isolate]
  exact sq_pos_of_ne_zero (mul_ne_zero hp (Real.sin_pos_of_pos_of_lt_pi h₀ hπ).ne')

theorem power_strict (β : ℝ) (hc : IsCutoff c) {v : Square N → ℝ} (hv : v ≠ 0) :
    0 < mean β c (power v) :=
  mean_positive (power_cont v) β hc (power_nonneg v) (power_near hv)

end ChargeLimit.Plaquette
