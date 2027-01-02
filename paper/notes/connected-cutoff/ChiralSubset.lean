import ChiralSourceSquares

/-! Log-submodularity at a fixed regular gauge field.
First regularize the fugacities, then pass through every coordinate face.
This does not require a nonzero massless partition function. -/
namespace Paper.Occupied
open Function Filter Topology
noncomputable section

private theorem cross_cancel {a b c d e f : ℝ}
    (he : 0 < e) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a * e ≤ c * f) (k : f * b ≤ d * e) : a * b ≤ c * d := by
  apply le_of_mul_le_mul_right _ he
  calc
    a * b * e = a * e * b := by ring
    _ ≤ c * f * b := mul_le_mul_of_nonneg_right h hb
    _ = c * (f * b) := by ring
    _ ≤ c * (d * e) := mul_le_mul_of_nonneg_left k hc
    _ = c * d * e := by ring

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
    (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (v : List ((Lattice N × Bool) × Fin 3))

private theorem chiralMass_kill (hu : Regular U) (hs : ∀ i, 0 < s i)
    (hv : chiralMass cut U s v = 0) (w : List ((Lattice N × Bool) × Fin 3)) :
    chiralMass cut U s (w ++ v) = 0 := by
  induction w with
  | nil => exact hv
  | cons p w ih =>
    have he := chiralMass_cons cut U s (w ++ v) p
    have hn : 0 ≤ chiralMass cut U (update s p 0) (w ++ v) := by
      apply chiralMass_nonneg cut U _ _ hu
      intro q
      by_cases h : q = p
      · subst q; simp
      · rw [update_of_ne h]; exact (hs q).le
    rw [ih] at he
    have hp := chiralMass_nonneg cut U s (p :: (w ++ v)) hu (fun i => (hs i).le)
    have hz : s p * chiralMass cut U s (p :: (w ++ v)) = 0 :=
      le_antisymm (by linarith only [hn,he]) (mul_nonneg (hs p).le hp)
    exact (mul_eq_zero.mp hz).resolve_left (hs p).ne'

private theorem chiral_single (hu : Regular U) (hs : ∀ i, 0 < s i)
    (p : (Lattice N × Bool) × Fin 3) (w : List ((Lattice N × Bool) × Fin 3))
    (hw : ∀ q ∈ w, p.1.2 = q.1.2) :
    chiralMass cut U s (p :: (w ++ v)) * chiralMass cut U s v ≤
      chiralMass cut U s (p :: v) * chiralMass cut U s (w ++ v) := by
  have hn := fun a => chiralMass_nonneg cut U s a hu (fun i => (hs i).le)
  induction w generalizing v with
  | nil => exact le_rfl
  | cons q w ih =>
    have h := ih (q :: v) (fun r hr => hw r (List.mem_cons_of_mem q hr))
    have k := chiralMass_pair_le cut U s v hu (fun i => (hs i).le) p q (hw q List.mem_cons_self)
    have hmove := chiralMass_move cut U s v q (p :: w)
    rw [List.cons_append,List.cons_append] at hmove
    have hm := chiralMass_move cut U s (w ++ v) p [q]
    rw [hmove,chiralMass_move cut U s v q w] at h
    simp only [List.cons_append,List.nil_append] at hm ⊢
    rw [← hm]
    by_cases hz : chiralMass cut U s (q :: v) = 0
    · have e := chiralMass_kill cut U s (q::v) hu hs hz (p::w)
      rw [List.cons_append,hmove] at e
      rw [e,zero_mul]
      exact mul_nonneg (hn _) (hn _)
    · rw [mul_comm (chiralMass cut U s (p::v))]
      exact cross_cancel (lt_of_le_of_ne (hn _) (Ne.symm hz)) (hn _) (hn _)
        (h.trans_eq (mul_comm _ _)) k

private theorem chiral_subset_strict (hu : Regular U) (hs : ∀ i, 0 < s i)
    (a b : List ((Lattice N × Bool) × Fin 3))
    (hab : ∀ p ∈ a, ∀ q ∈ b, p.1.2 = q.1.2) :
    chiralMass cut U s (a ++ (b ++ v)) * chiralMass cut U s v ≤
      chiralMass cut U s (a ++ v) * chiralMass cut U s (b ++ v) := by
  have hn := fun w => chiralMass_nonneg cut U s w hu (fun i => (hs i).le)
  induction a using List.reverseRecOn generalizing v with
  | nil => simp [mul_comm]
  | append_singleton a p ih =>
    have h := ih (p::v) (fun r hr => hab r (List.mem_append_left _ hr))
    have k := chiral_single cut U s v hu hs p b (hab p (by simp))
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [← chiralMass_move cut U s v p b] at k
    have hm : chiralMass cut U s (a ++ p :: (b ++ v)) =
        chiralMass cut U s (a ++ (b ++ p :: v)) := by
      rw [chiralMass_move cut U s (b ++ v) p a,← List.append_assoc a b (p::v),
        chiralMass_move cut U s v p (a ++ b),List.append_assoc]
    rw [hm]
    by_cases hz : chiralMass cut U s (p::v) = 0
    · have e := chiralMass_kill cut U s (p::v) hu hs hz (a ++ b)
      rw [List.append_assoc] at e
      rw [e,zero_mul]
      exact mul_nonneg (hn _) (hn _)
    · exact cross_cancel (lt_of_le_of_ne (hn _) (Ne.symm hz)) (hn _) (hn _) h
        (k.trans_eq (mul_comm _ _))

private theorem chiralMass_line (p : (Lattice N × Bool) × Fin 3) :
    Continuous fun t => chiralMass cut U (update s p t) v := by
  simp_rw [show (fun t => chiralMass cut U (update s p t) v) =
      fun t => chiralMass cut U (update s p 0) v + t * chiralMass cut U (update s p 0) (p :: v)
      from funext (chiralMass_update cut U s v p)]
  exact continuous_const.add (continuous_id.mul continuous_const)

/-- Arbitrary same-chirality groups in the presence of unrestricted spectator pairs
and real nonnegative sources. Repetition and singular backgrounds are allowed. -/
theorem chiralMass_subset (hu : Regular U) (hs : ∀ i, 0 ≤ s i)
    (a b : List ((Lattice N × Bool) × Fin 3))
    (hab : ∀ p ∈ a, ∀ q ∈ b, p.1.2 = q.1.2) :
    chiralMass cut U s (a ++ (b ++ v)) * chiralMass cut U s v ≤
      chiralMass cut U s (a ++ v) * chiralMass cut U s (b ++ v) := by
  have aux (w : Finset ((Lattice N × Bool) × Fin 3)) :
      ∀ y : (Lattice N × Bool) × Fin 3 → ℝ, (∀ i, 0 ≤ y i) → (∀ i, i ∉ w → 0 < y i) →
        chiralMass cut U y (a ++ (b ++ v)) * chiralMass cut U y v ≤
          chiralMass cut U y (a ++ v) * chiralMass cut U y (b ++ v) := by
    induction w using Finset.induction_on with
    | empty =>
      intro y _ hy
      exact chiral_subset_strict cut U y v hu (fun i => hy i (Finset.notMem_empty _)) a b hab
    | @insert p w _ ih =>
      intro y hy hyw
      have ht (l : List ((Lattice N × Bool) × Fin 3)) :
          Tendsto (fun t => chiralMass cut U (update y p t) l) (𝓝[>] (y p))
            (𝓝 (chiralMass cut U y l)) := by
        simpa only [update_eq_self] using
          (chiralMass_line cut U y l p).continuousWithinAt (s:=Set.Ioi (y p)) (x:=y p) |>.tendsto
      apply le_of_tendsto_of_tendsto ((ht _).mul (ht _)) ((ht _).mul (ht _))
      filter_upwards [self_mem_nhdsWithin] with t ht'
      have ht0 : 0 < t := (hy p).trans_lt ht'
      apply ih
      · intro i
        by_cases hi : i = p
        · subst i; rw [update_self]; exact ht0.le
        · rw [update_of_ne hi]; exact hy i
      · intro i hi
        by_cases hip : i = p
        · subst i; rw [update_self]; exact ht0
        · rw [update_of_ne hip]; exact hyw i (by simp [hip,hi])
  exact aux Finset.univ s hs (by simp)

end
end Paper.Occupied
