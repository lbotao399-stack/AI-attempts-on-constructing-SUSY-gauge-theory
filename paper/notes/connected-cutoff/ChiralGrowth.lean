import ChiralSubset

/-! Bounds for all orders and all one-chirality source increments using only
single-pair readings in the original regular background. -/
namespace Paper.Occupied
open Function
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
    (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (v : List ((Lattice N × Bool) × Fin 3))

/-- No division; even when the base vanishes, the singleton case is exact. -/
theorem chiralMass_higher (hu : Regular U) (hs : ∀ i, 0 ≤ s i)
    (w : List ((Lattice N × Bool) × Fin 3)) (hne : w ≠ [])
    (hw : ∀ p ∈ w, ∀ q ∈ w, p.1.2 = q.1.2) :
    chiralMass cut U s (w ++ v) * chiralMass cut U s v ^ (w.length - 1) ≤
      (w.map fun p => chiralMass cut U s (p :: v)).prod := by
  have hn := fun l => chiralMass_nonneg cut U s l hu hs
  induction w with
  | nil => exact (hne rfl).elim
  | cons p w ih =>
    by_cases he : w = []
    · subst w
      simp
    have h := ih he (fun i hi j hj => hw i (List.mem_cons_of_mem p hi)
        j (List.mem_cons_of_mem p hj))
    have k := chiralMass_subset cut U s v hu hs [p] w (by
      intro i hi j hj
      rw [List.mem_singleton] at hi
      subst i
      exact hw p List.mem_cons_self j (List.mem_cons_of_mem p hj))
    have hl : 0 < w.length := List.length_pos_iff.mpr he
    simp only [List.length_cons,Nat.add_sub_cancel,List.map_cons,List.prod_cons]
    calc
      _ = chiralMass cut U s ([p] ++ (w ++ v)) * chiralMass cut U s v *
          chiralMass cut U s v ^ (w.length-1) := by
            rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hl]
            rfl
      _ ≤ chiralMass cut U s ([p] ++ v) * chiralMass cut U s (w ++ v) *
          chiralMass cut U s v ^ (w.length-1) :=
        mul_le_mul_of_nonneg_right k (pow_nonneg (hn _) _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (hn _)

variable (t : (Lattice N × Bool) × Fin 3 → ℝ)

def chiralRaise : List ((Lattice N × Bool) × Fin 3) → ((Lattice N × Bool) × Fin 3 → ℝ)
  | [] => s
  | p :: w => update (chiralRaise w) p (chiralRaise w p + t p)

theorem chiralRaise_nodup (w : List ((Lattice N × Bool) × Fin 3)) (hw : w.Nodup)
    (p : (Lattice N × Bool) × Fin 3) :
    chiralRaise s t w p = s p + if p ∈ w then t p else 0 := by
  induction w with
  | nil => simp [chiralRaise]
  | cons q w ih =>
    rw [List.nodup_cons] at hw
    rw [chiralRaise]
    by_cases he : p = q
    · subst p
      rw [update_self,ih hw.2,if_neg hw.1,if_pos List.mem_cons_self,add_zero]
    · rw [update_of_ne he,ih hw.2]
      simp [he]

theorem chiralMass_step (p : (Lattice N × Bool) × Fin 3) (z : ℝ) :
    chiralMass cut U (update s p (s p + z)) v =
      chiralMass cut U s v + z * chiralMass cut U s (p :: v) := by
  have h : chiralMass cut U s (p::v) = chiralMass cut U (update s p 0) (p::v) := by
    rw [chiralMass_cons cut U s (p::v) p,chiralMass_repeat cut U s (p::p::v) (by simp),
      mul_zero,add_zero]
  rw [chiralMass_update,chiralMass_cons cut U s v p,h]
  ring

private theorem chiralRaise_linear (ht : ∀ i, 0 ≤ t i)
    (w : List ((Lattice N × Bool) × Fin 3)) (v' : List ((Lattice N × Bool) × Fin 3))
    (a b : ℝ) (h : ∀ l : List ((Lattice N × Bool) × Fin 3), (∀ q ∈ l, q ∈ w) →
      chiralMass cut U s (l ++ v) * a ≤ chiralMass cut U s (l ++ v') * b) :
    chiralMass cut U (chiralRaise s t w) v * a ≤
      chiralMass cut U (chiralRaise s t w) v' * b := by
  induction w generalizing v v' with
  | nil => exact h [] (by simp)
  | cons p w ih =>
    have h₁ := ih v v' (fun l hl => h l (fun q hq => List.mem_cons_of_mem p (hl q hq)))
    have h₂ := ih (p::v) (p::v') (by
      intro l hl
      have a := h (l ++ [p]) (by
        intro q hq
        rcases List.mem_append.mp hq with e|e
        · exact List.mem_cons_of_mem p (hl q e)
        · rw [List.mem_singleton] at e
          exact List.mem_cons.mpr (Or.inl e))
      simpa only [List.append_assoc,List.singleton_append] using a)
    rw [chiralRaise,chiralMass_step,chiralMass_step cut U _ v',add_mul,add_mul,mul_assoc (t p),
      mul_assoc (t p)]
    exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (ht p))

/-- Raising other sources of the same chirality decreases the conditional
one-pair reading, stated directly as a cross-product inequality. -/
theorem chiralRaise_single (hu : Regular U) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (w : List ((Lattice N × Bool) × Fin 3)) (p : (Lattice N × Bool) × Fin 3)
    (hw : ∀ q ∈ w, p.1.2 = q.1.2) :
    chiralMass cut U (chiralRaise s t w) (p::v) * chiralMass cut U s v ≤
      chiralMass cut U s (p::v) * chiralMass cut U (chiralRaise s t w) v := by
  rw [mul_comm (chiralMass cut U s (p::v))]
  apply chiralRaise_linear cut U s (p::v) t ht w v
  intro l hl
  rw [chiralMass_move cut U s v p l,mul_comm _ (chiralMass cut U s (p::v))]
  exact chiralMass_subset cut U s v hu hs [p] l (by
    intro r hr q hq
    rw [List.mem_singleton] at hr
    subst r
    exact hw q (hl q hq))

/-- All finite increments on one chirality, with no denominator hypothesis. -/
theorem chiralMass_growth (hu : Regular U) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (w : List ((Lattice N × Bool) × Fin 3)) (hw : ∀ p ∈ w, ∀ q ∈ w, p.1.2 = q.1.2) :
    chiralMass cut U (chiralRaise s t w) v * chiralMass cut U s v ^ w.length ≤
      chiralMass cut U s v *
        (w.map fun p => chiralMass cut U s v + t p * chiralMass cut U s (p::v)).prod := by
  have hn := fun l => chiralMass_nonneg cut U s l hu hs
  induction w with
  | nil => simp [chiralRaise]
  | cons p w ih =>
    have h := ih (fun i hi j hj => hw i (List.mem_cons_of_mem p hi) j (List.mem_cons_of_mem p hj))
    have k := chiralRaise_single cut U s v t hu hs ht w p
      (fun q hq => hw p List.mem_cons_self q (List.mem_cons_of_mem p hq))
    have ha : chiralMass cut U (chiralRaise s t (p::w)) v * chiralMass cut U s v ≤
        (chiralMass cut U s v + t p * chiralMass cut U s (p::v)) *
          chiralMass cut U (chiralRaise s t w) v := by
      rw [chiralRaise,chiralMass_step,add_mul,add_mul,mul_assoc (t p),mul_assoc (t p),
        mul_comm _ (chiralMass cut U s v)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left k (ht p))
    rw [List.length_cons,pow_succ',← mul_assoc,List.map_cons,List.prod_cons]
    refine (mul_le_mul_of_nonneg_right ha (pow_nonneg (hn _) _)).trans ?_
    rw [mul_assoc,mul_left_comm (chiralMass cut U s v)]
    exact mul_le_mul_of_nonneg_left h (add_nonneg (hn _) (mul_nonneg (ht _) (hn _)))

end
end Paper.Occupied
