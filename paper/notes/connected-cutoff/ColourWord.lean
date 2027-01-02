import ColourPair
import ColourExpansion

/-! # Exact contact terms of every signed mass moment -/
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
namespace Paper.Occupied
open Matrix MeasureTheory ConnectedCutoff
noncomputable section
variable {N : ℕ+}

theorem shear_colour_word (B : FieldOp N) (v : List ((Lattice N × Bool) × Fin 3))
    (hd : v.Nodup) (R : Grassmann N) :
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      (subst second R * subst shear (subst first (v.map colourPair).prod))) =
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      subst second (R * (v.map fun p => colourPair p - 1).prod)) := by
  induction v using List.reverseRecOn generalizing R with
  | nil => simp
  | append_singleton v p ih =>
    rw [List.nodup_append] at hd
    have hn : p ∉ v := fun h => hd.2.2 p h p (List.mem_singleton_self _) rfl
    have h := shear_colour_last B v R p hn
    dsimp only at h
    simp only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton]
    rw [map_mul (subst first),map_mul (subst shear),← mul_assoc (subst second R),h,
      mul_assoc (subst second R),colour_second_commute p,← mul_assoc (subst second R),
      ← map_mul (subst second),ih hd.1,mul_assoc R,← colour_sub_commute p]

theorem fiber_colour_word :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (cut : Lattice N) (U : GaugeField N)
      (v : List ((Lattice N × Bool) × Fin 3)), v.Nodup →
      fiber cut U (v.map colourPair).prod =
        c * berezin (gaussian (onSpin chargeConj * overlap cut U) *
          (v.map fun p => colourPair p - 1).prod) := by
  refine ⟨_,gaussian_ne (field_unit (N:=N)) charge_transpose,fun cut U v hd => ?_⟩
  have e := shear_colour_word (onSpin chargeConj * overlap cut U) v hd 1
  rw [map_one,one_mul,one_mul] at e
  rw [fiber_apply,← berezin_change (shear_kernel cut U) shear_det,e]
  exact second_integral _ _ _

def physicalContact {j : ℕ} (v : Fin j → Lattice N × Bool) : Grassmann N :=
  ∑ a : Fin j → Fin 3, if (List.ofFn fun i => (v i,a i)).Nodup then
    (List.ofFn fun i => colourPair (v i,a i) - 1).prod else 0

theorem fiber_contact :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (cut : Lattice N) (U : GaugeField N),
      fiber cut U 1 = c * berezin (gaussian (onSpin chargeConj * overlap cut U)) ∧
      ∀ {j : ℕ} (v : Fin j → Lattice N × Bool),
      fiber cut U (List.ofFn fun i => signedPair (v i)).prod =
        c * berezin (gaussian (onSpin chargeConj * overlap cut U) * physicalContact v) := by
  obtain ⟨c,hc,he⟩ := fiber_colour_word (N:=N)
  refine ⟨c,hc,fun cut U => ⟨by simpa using he cut U [] List.nodup_nil,?_⟩⟩
  intro j v
  simp_rw [signedPair_colours]
  rw [colour_expansion v colourPair,map_sum,physicalContact,Finset.mul_sum,map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hd : (List.ofFn fun i => (v i,a i)).Nodup
  · rw [if_pos hd]
    simpa only [List.map_ofFn,Function.comp_def] using he cut U _ hd
  · have hz := repeated_pair_zero colourPair (fun _ t => colourPair_commute t _)
      colourPair_square _ hd
    simp only [List.map_ofFn,Function.comp_def] at hz
    rw [if_neg hd,hz,map_zero,mul_zero,map_zero,mul_zero]

theorem sigmaSiteMoment_eq_contact (cut : Lattice N) (μ : Measure (GaugeField (N*2)))
    {j : ℕ} (v : Fin j → Lattice N × Bool) :
    sigmaSiteMoment cut μ v =
      (∫ U, berezin (gaussian (onSpin chargeConj * overlap cut (fermionLinks U)) *
        physicalContact v) ∂μ) /
      ∫ U, berezin (gaussian (onSpin chargeConj * overlap cut (fermionLinks U))) ∂μ := by
  obtain ⟨c,hc,he⟩ := fiber_contact (N:=N)
  simp only [sigmaSiteMoment,fun U => (he cut U).1,fun U => (he cut U).2 v,
    integral_const_mul]
  exact mul_div_mul_left _ _ hc

end
end Paper.Occupied
