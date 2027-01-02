import PhysicalPair
import ShearSupport

/-! # Shear for a site-separated word of gluino generators

The copies are kept in their original order. The only derivatives acting
on the preceding factors have indices on the site of the last generator.
Both flanking polynomials on the second copy are unrestricted. -/
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open Matrix
noncomputable section

section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem left_through_second (p : n) (R : Grass n) :
    ∃ S : Grass n, (gen (Sum.inl p) : Grass (n ⊕ n)) * subst second R =
      subst second S * gen (Sum.inl p) := by
  induction R using grass_induction with
  | one => exact ⟨1,by simp⟩
  | add X Y hX hY =>
    obtain ⟨X',he⟩ := hX
    obtain ⟨Y',hf⟩ := hY
    exact ⟨X' + Y',by rw [map_add,map_add,mul_add,add_mul,he,hf]⟩
  | smul c X hX =>
    obtain ⟨X',he⟩ := hX
    exact ⟨c • X',by rw [map_smul,map_smul,mul_smul_comm,smul_mul_assoc,he]⟩
  | mul X q hX =>
    obtain ⟨X',he⟩ := hX
    refine ⟨-(X' * gen q),?_⟩
    rw [map_mul,map_neg,map_mul,shear_second_gen,← mul_assoc,he,mul_assoc,
      gen_swap (Sum.inl p) (Sum.inr q),mul_neg,neg_mul,mul_assoc]

private theorem deriv_mul_second {p : n} {Y : Grass (n ⊕ n)}
    (h : deriv (Sum.inl p) Y = 0) (S : Grass n) :
    deriv (Sum.inl p) (Y * subst second S) = 0 := by
  induction S using grass_induction with
  | one => rw [map_one,mul_one,h]
  | add X Z hX hZ => rw [map_add,mul_add,map_add,hX,hZ,add_zero]
  | smul c X hX => rw [map_smul,mul_smul_comm,map_smul,hX,smul_zero]
  | mul X q hX =>
    rw [map_mul (subst second),shear_second_gen,← mul_assoc,deriv_gen,if_neg (by simp),hX,zero_mul,sub_zero]

theorem gaussian_left_absent {C B : Matrix n n ℂ} (a : Cᵀ = -C) (s : C*C = -1)
    (Y : Grass (n ⊕ n)) (p : n)
    (hY : ∀ r, C p r ≠ 0 → deriv (Sum.inl r) Y = 0) (R : Grass n) :
    berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) *
      (Y * (gen (Sum.inl p) * subst second R))) = 0 := by
  obtain ⟨S,hS⟩ := left_through_second p R
  rw [hS,← mul_assoc Y,gaussian_parts a s]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases e : C p r = 0
  · rw [e,zero_mul]
  · rw [deriv_mul_second (hY r e),mul_zero,map_zero,mul_zero]

end

variable {N : ℕ+}

theorem shear_spin_support (w : List (Component N)) (R : Grassmann N)
    (x : Lattice N) (hx : ∀ p ∈ w, p.1 ≠ x) (α : Fin 4) (a : Fin 3) :
    deriv (Sum.inl (x,α,a)) (subst second R * subst shear (subst first (word w))) = 0 := by
  induction w using List.reverseRecOn with
  | nil => simp [word,deriv_second_zero]
  | append_singleton w p ih =>
    have hw := ih (fun q hq => hx q (List.mem_append_left _ hq))
    have hn : (Sum.inl (x,α,a) : Component N ⊕ Component N) ≠ Sum.inl p :=
      fun e => hx p (by simp) (congrArg Prod.fst (Sum.inl_injective e)).symm
    have he : subst shear (subst first (gen p)) = gen (Sum.inl p) + gen (Sum.inr p) :=
      shear_gluino p
    rw [word_append,word_single,map_mul (subst first),map_mul (subst shear),← mul_assoc,
      he,mul_add,map_add,deriv_gen,if_neg hn,deriv_gen,if_neg (by simp),
      hw,zero_mul,zero_mul,sub_zero,add_zero]

theorem shear_spin_word (B : FieldOp N) (w : List (Component N))
    (hd : (w.map Prod.fst).Nodup) (R S : Grassmann N) :
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      ((subst second R * subst shear (subst first (word w))) * subst second S)) =
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      subst second (R * (word w * S))) := by
  induction w using List.reverseRecOn generalizing S with
  | nil => simp [word]
  | append_singleton w p ih =>
    simp only [List.map_append,List.map_singleton,List.nodup_append] at hd
    have hx : ∀ q ∈ w, q.1 ≠ p.1 := fun q hq =>
      hd.2.2 q.1 (List.mem_map.mpr ⟨q,hq,rfl⟩) p.1 (List.mem_singleton_self _)
    have h0 := gaussian_left_absent (B:=B) charge_transpose field_square
      _ p (charge_row_deriv p.1 _ (shear_spin_support w R p.1 hx) p.2.1 p.2.2) S
    have he : subst shear (subst first (gen p)) = gen (Sum.inl p) + gen (Sum.inr p) :=
      shear_gluino p
    rw [word_append,word_single,map_mul (subst first),map_mul (subst shear),
      ← mul_assoc (subst second R),he,mul_assoc _ (gen (Sum.inl p) + _),
      add_mul,mul_add,mul_add,map_add,h0,zero_add,← shear_second_gen p,
      ← map_mul (subst second),mul_assoc (word w),ih hd.1]

variable (cut : Lattice N) (U : GaugeField N)

theorem fiber_spin_word (w : List (Component N)) (hd : (w.map Prod.fst).Nodup) :
    fiber cut U (word w) =
      body (partialIntegral (subst first (gaussianOn (-onSpin (N:=N) chargeConj)))) *
        berezin (gaussian (onSpin chargeConj * overlap cut U) * word w) := by
  have e := shear_spin_word (onSpin chargeConj * overlap cut U) w hd 1 1
  rw [map_one,one_mul,mul_one,mul_one,one_mul] at e
  rw [fiber_apply,← berezin_change (shear_kernel cut U) shear_det,e]
  exact second_integral _ _ _

theorem physical_spin_word (hu : Regular U) (w : List (Component N))
    (hd : (w.map Prod.fst).Nodup) :
    fiber cut U (word w) / sigmaConstant N = amplitude cut U (word w) := by
  rw [div_eq_iff sigmaConstant_ne,fiber_spin_word cut U w hd,← physical_reading cut U hu,
    sigmaConstant]
  ring

end
end Paper.Occupied
