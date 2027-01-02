import ReverseOverlap

/-! # Reverse overlap along a changing lattice

Level k is the microscopic input. A single noise bound is used at level
zero. Each reverse step contributes its own conditional overlap factor.
-/
namespace Paper.Occupied
open YM YM.Lattice YM.Wilson MeasureTheory
noncomputable section

section Path
variable {G : Gauge} {s : ℕ → Side} (T : ∀ i, RG.StepData (s i) (s (i+1)))
    (β : ℕ → ℝ) {k i : ℕ}

/-- Push the given fine density to any coarser level of this same path. -/
def overlapPush (p : Config G (s k) → ℝ) (hi : i ≤ k) : Config G (s i) → ℝ :=
  Nat.decreasingInduction (motive := fun j (_ : j ≤ k) => Config G (s j) → ℝ)
    (fun j _ => (T j).push (β j)) p hi

theorem overlapPush_self (p : Config G (s k) → ℝ) : overlapPush T β p (le_refl k) = p := by
  rw [overlapPush, Nat.decreasingInduction_self]

theorem overlapPush_step (p : Config G (s k) → ℝ) (hi : i < k) :
    overlapPush T β p hi.le = (T i).push (β i) (overlapPush T β p hi) := by
  unfold overlapPush
  exact Nat.decreasingInduction_succ_left
    (motive := fun j (_ : j ≤ k) => Config G (s j) → ℝ)
    (fun j _ => (T j).push (β j)) p hi hi.le

theorem overlapPush_law (ht : ∀ j < k, (T j).IsKernel (β j) G)
    {p : Config G (s k) → ℝ} (hp : Integrable p (prior G (s k)))
    (hp0 : ∀ᵐ U ∂prior G (s k), 0 ≤ p U) (hi : i ≤ k) :
    Integrable (overlapPush T β p hi) (prior G (s i)) ∧
    (∀ᵐ V ∂prior G (s i), 0 ≤ overlapPush T β p hi V) ∧
    (∫ V, overlapPush T β p hi V ∂prior G (s i)) = ∫ U, p U ∂prior G (s k) := by
  induction hi using Nat.decreasingInduction with
  | self => rw [overlapPush_self]; exact ⟨hp, hp0, rfl⟩
  | of_succ j hj ih =>
    rw [overlapPush_step T β p hj]
    refine ⟨RG.StepData.push_integrable (ht j hj) _ ih.1, ?_,
      (RG.StepData.push_integral (ht j hj) _ ih.1).trans ih.2.2⟩
    exact ae_of_all _ fun V => integral_nonneg_of_ae
      (ih.2.1.mono fun U hu => mul_nonneg ((ht j hj).positive U V) hu)

/-- Cross-multiplied conditional overlap, with no division by a density. -/
def ReversePath (a : ℕ → ℝ) (p q : Config G (s k) → ℝ) : Prop :=
  ∀ j (hj : j < k), ∀ᵐ V ∂prior G (s j),
    a j * (overlapPush T β p hj.le V * overlapPush T β q hj.le V) ≤
      (T j).push (β j) (fun U =>
        min (overlapPush T β p hj U * overlapPush T β q hj.le V)
            (overlapPush T β q hj U * overlapPush T β p hj.le V)) V

theorem reverse_overlap_path (a : ℕ → ℝ) (hk : 0 < k)
    (ht : ∀ j < k, (T j).IsKernel (β j) G) (ha : ∀ j < k, 0 ≤ a j)
    {p q : Config G (s k) → ℝ} (hp : Integrable p (prior G (s k)))
    (hq : Integrable q (prior G (s k))) (hp0 : ∀ᵐ U ∂prior G (s k), 0 ≤ p U)
    (hq0 : ∀ᵐ U ∂prior G (s k), 0 ≤ q U) (hr : ReversePath T β a p q)
    {b : ℝ} (hb : |β 0 * (T 0).kernel.penalty| ≤ b) :
    (∏ j ∈ Finset.range k, a j) * (Real.exp (-(b*2*Fintype.card (Edge (Site (s 0))))) *
      min (∫ U, p U ∂prior G (s k)) (∫ U, q U ∂prior G (s k))) ≤
      ∫ U, min (p U) (q U) ∂prior G (s k) := by
  let L := Real.exp (-(b*2*Fintype.card (Edge (Site (s 0))))) *
    min (∫ U, p U ∂prior G (s k)) (∫ U, q U ∂prior G (s k))
  have H (j : ℕ) (hj : j ≤ k) :
      (∏ i ∈ Finset.range j, a i) * L ≤
        ∫ V, min (overlapPush T β p hj V) (overlapPush T β q hj V) ∂prior G (s j) := by
    induction j with
    | zero =>
      have P := overlapPush_law T β ht hp hp0 hk
      have Q := overlapPush_law T β ht hq hq0 hk
      have h := push_overlap_lower (ht 0 hk) P.1 Q.1 P.2.1 Q.2.1 hb
      rw [P.2.2, Q.2.2] at h
      rw [Finset.prod_range_zero, one_mul, overlapPush_step T β p hk, overlapPush_step T β q hk]
      exact h
    | succ j ih =>
      have P := overlapPush_law T β ht hp hp0 hj
      have Q := overlapPush_law T β ht hq hq0 hj
      have h := hr j hj
      have hprev := ih (Nat.le_of_succ_le hj)
      simp only [overlapPush_step T β p hj, overlapPush_step T β q hj] at h hprev
      rw [Finset.prod_range_succ, mul_comm _ (a j), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hprev (ha j hj)).trans
        (reverse_overlap_step (ht j hj) P.1 Q.1 P.2.1 Q.2.1 h)
  simpa only [overlapPush_self] using H k (le_refl k)

end Path

open YM.CF YM.CF.Cube YM.CF.Vale

/-- The index of the actual Gold kernel is fixed by the fine endpoint k. -/
theorem mesh_reverse_overlap {K : Pressure.Teller SU.group} {R : RG.Patch}
    {D : Precision.ChartRatio SU.group} (V : Grace K R D) (m B : Side)
    (β a : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (ha : ∀ j < k, 0 ≤ a j)
    {p q : Config SU.group (More (cell m B R.L k)) → ℝ}
    (hp : Integrable p (prior SU.group _)) (hq : Integrable q (prior SU.group _))
    (hp0 : ∀ᵐ U ∂prior SU.group _, 0 ≤ p U) (hq0 : ∀ᵐ U ∂prior SU.group _, 0 ≤ q U)
    (hr : ReversePath (s := fun j => More (cell m B R.L j)) (k := k)
      (fun j => V.L.op (k-1-j) (kint m B R.L j)) β a p q)
    {b : ℝ} (hb : |β 0 * K.bind.penalty| ≤ b) :
    (∏ j ∈ Finset.range k, a j) *
      (Real.exp (-(b*2*Fintype.card (Edge (Site (More (cell m B R.L 0)))))) *
        min (∫ U, p U ∂prior SU.group _) (∫ U, q U ∂prior SU.group _)) ≤
      ∫ U, min (p U) (q U) ∂prior SU.group _ := by
  refine reverse_overlap_path (s := fun j => More (cell m B R.L j))
    (fun j => V.L.op (k-1-j) (kint m B R.L j)) β a hk ?_ ha hp hq hp0 hq0 hr hb
  intro j _
  apply RG.StepData.isKernel
  rw [V.L.patch_x]
  exact V.L.cloth

end
end Paper.Occupied
