import ChargeLimit.MeanWick
import Mathlib.Data.List.Indexes

/-! Conversion in the other direction from the cone restrictions.
All prefixes, including the empty prefix, are covered. The Fourier
convention in the multiplier is cycles, the one in the target is
radians with the Lorentz metric. -/
noncomputable section
open Paper MeasureTheory FourierTransform Complex
open scoped FourierTransform Real SchwartzMap
namespace ChargeLimit.Tubes
open Physical Ordered GNS Spectral
variable {k n : ℕ}

lemma allowed_freq {x : X} (h : x ∈ allowed n) :
    ∃ p : Fin 4 → ℝ, 0 ≤ p 3 ∧ 0 ≤ lorentzForm p p ∧ freq p = x := by
  let p := fun i => metric i * x i * (2*π)
  have ht : 0 ≤ x 3 := h.2.1
  refine ⟨p,?_,?_,?_⟩
  · simp only [p,metric,if_true,one_mul]
    positivity
  · have he : lorentzForm p p = lorentzForm x x * (2*π)^2 := by
      rw [lorentzForm,lorentzForm,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold p metric
      split <;> ring
    rw [he]
    exact mul_nonneg h.2.2 (sq_nonneg _)
  ext i
  change metric i * (metric i * x i * (2*π)) / (2*π) = x i
  rw [← mul_assoc,mul_div_cancel_right₀ _ (by positivity : (2:ℝ)*π ≠ 0)]
  unfold metric
  split <;> ring

lemma outside_allowed {g : Test} (hg : g ∈ outside) (n : ℕ) :
    ∀ x ∈ allowed n, (𝓕⁻ g : Test) x = 0 := by
  intro x hx
  obtain ⟨p,ht,hp,rfl⟩ := allowed_freq hx
  rw [← fourier_phase,fourier_fourierInv_eq]
  exact hg p ht hp

lemma later_joined (u v : Word) (a : X) :
    tuple (fun i => ((u ++ v).get i).1) (later u.length a (fun i => ((u ++ v).get i).2)) =
      joined a u v := by
  let h (i : ℕ) (e : Paper.Field × Test) :=
    (e.1,if u.length ≤ i then CoreDomain.push a 1 e.2 else e.2)
  have he : u.mapIdx h = u := by
    rw [List.mapIdx_eq_ofFn]
    simpa only [h,not_le.mpr (Fin.isLt _),if_false,Prod.mk.eta] using List.ofFn_get u
  have hf : (u ++ v).mapIdx h = joined a u v := by
    rw [List.mapIdx_append,he]
    unfold joined shiftWord
    apply congrArg (u ++ ·)
    apply List.ext_getElem (by simp)
    intros
    simp [h]
  rw [← hf,List.mapIdx_eq_ofFn]
  rfl

variable {T : QuantumTheory} (W : SectorBase T)

theorem integral_later {l : Fin k → Paper.Field}
    (hr : Restricted (frequency (distribution (vacuumNumber (kinBase W)) l)))
    (f : Fin k → Test) {g : Test} (hg : g ∈ outside) (n : ℕ) :
    Integrable (fun a => g a * vacuumNumber (kinBase W) (tuple l (later n a f))) ∧
    (∫ a, g a * vacuumNumber (kinBase W) (tuple l (later n a f))) = 0 := by
  have he := integrate_waves (frequency (distribution (vacuumNumber (kinBase W)) l))
    (𝓕⁻ (productTest f)) g (tailSum k n) (diagonal k n) (dual_pair n)
  rw [hr n _ (outside_allowed hg n)] at he
  simp_rw [fun a => (represents_distribution W l).modulated n a f _ (product_apply f)] at he
  exact he

end ChargeLimit.Tubes
