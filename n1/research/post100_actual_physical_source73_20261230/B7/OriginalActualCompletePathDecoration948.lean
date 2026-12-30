import OriginalActualCompleteContinuedPath948
import OriginalActualWholeMatchingAggregate851

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix
namespace OriginalActualCompletePathMatrix948
open XuGap.MagneticGrid
variable {n o : Type} [Fintype n] [Fintype o]

/-- At each literal slot the decoration is the actual open endpoint/path,
the actual pair target/path, or the unique acceptor. -/
abbrev SlotPath (O : PathMatrix n o) (C : PathMatrix n n) (i : n) :=
  Sum (Σ k : o, O.Path i k) (Sum (Σ k : n, C.Path i k) Unit)

noncomputable instance slotPathFinite (O : PathMatrix n o) (C : PathMatrix n n) (i : n) :
    Fintype (SlotPath O C i) := by
  letI : ∀ k : o, Fintype (O.Path i k) := fun k => O.finite i k
  letI : ∀ k : n, Fintype (C.Path i k) := fun k => C.finite i k
  unfold SlotPath
  infer_instance

def slotDec (O : PathMatrix n o) (C : PathMatrix n n) (i : n) :
    SlotPath O C i → ActualChoice851 n
  | .inl _ => .inl ()
  | .inr (.inl p) => .inr (.inl p.1)
  | .inr (.inr _) => .inr (.inr ())

noncomputable def slotWeight (O : PathMatrix n o) (C : PathMatrix n n) (h : ℝ) (i : n) :
    SlotPath O C i → ℝ
  | .inl p => ‖O.coef i p.1 p.2‖ * O.weight i p.1 p.2
  | .inr (.inl p) => (‖C.coef i p.1 p.2‖ * C.weight i p.1 p.2)/h^2
  | .inr (.inr _) => 1

omit [Fintype n] [Fintype o] in
theorem slotWeight_nonneg (O : PathMatrix n o) (C : PathMatrix n n) (h : ℝ) (i : n)
    (p : SlotPath O C i) : 0 ≤ slotWeight O C h i p := by
  rcases p with p | (p | p)
  · exact mul_nonneg (norm_nonneg _) (O.weight_nonneg i p.1 p.2)
  · exact div_nonneg (mul_nonneg (norm_nonneg _) (C.weight_nonneg i p.1 p.2)) (sq_nonneg h)
  · simp [slotWeight]

theorem slotPrice_sum (O : PathMatrix n o) (C : PathMatrix n n) (h u : ℝ) (i : n) :
    (∑ p : SlotPath O C i, slotWeight O C h i p * actualPathAux851 u (slotDec O C i p)) =
      (∑ k, absPrice O i k)+(∑ k, absPrice C i k)/(u*h^2)+u := by
  letI : ∀ k : o, Fintype (O.Path i k) := fun k => O.finite i k
  letI : ∀ k : n, Fintype (C.Path i k) := fun k => C.finite i k
  simp only [slotPathFinite, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique,
    slotWeight, slotDec, actualPathAux851, mul_one, one_mul, absPrice]
  have hterm (k : n) (p : C.Path i k) :
      (‖C.coef i k p‖ * C.weight i k p) / h^2 * (1/u) =
        (‖C.coef i k p‖ * C.weight i k p)/(u*h^2) := by
    rw [div_mul_div_comm, mul_one, mul_comm (h^2) u]
  simp_rw [hterm, ← Finset.sum_div]
  ring

theorem actualSlotPathPrice (O : PathMatrix n o) (C : PathMatrix n n)
    (a b h : ℝ) (hb : 0 < b) (hh : 0 < h)
    (hO : PathRow O a) (hC : PathRow C b) (i : n) :
    (∑ p : SlotPath O C i, slotWeight O C h i p *
      actualPathAux851 (Real.sqrt b/h) (slotDec O C i p)) ≤ a+2*(Real.sqrt b/h) := by
  rw [slotPrice_sum]
  have hs := Real.sqrt_pos.2 hb
  have hd : 0 < (Real.sqrt b/h)*h^2 := mul_pos (div_pos hs hh) (pow_pos hh 2)
  have hq := div_le_div_of_nonneg_right (hC i) hd.le
  have he : b/((Real.sqrt b/h)*h^2) = Real.sqrt b/h := by
    apply (div_eq_iff hd.ne').2
    calc
      b = (Real.sqrt b)^2 := (Real.sq_sqrt hb.le).symm
      _ = (Real.sqrt b/h)*((Real.sqrt b/h)*h^2) := by
        field_simp [hh.ne']
        ring_nf
        rw [Real.sq_sqrt hb.le, mul_comm b (h^2)]
  rw [he] at hq
  linarith [hO i]

theorem actualSlotPathAggregate {S : Type} [Fintype S] [DecidableEq S] [LT n]
    (key : S ↪ n) (O : PathMatrix n o) (C : PathMatrix n n)
    (a b h : ℝ) (hb : 0 < b) (hh : 0 < h)
    (hO : PathRow O a) (hC : PathRow C b) :
    (∑ d : ∀ s, SlotPath O C (key s),
      actualValidPathBareWeight851 key (fun s => slotDec O C (key s))
        (fun s => slotWeight O C h (key s)) d) ≤ (a+2*(Real.sqrt b/h))^(Fintype.card S) := by
  apply actualFullPathMatchingAggregate851 key _ _ (Real.sqrt b/h) _
    (div_pos (Real.sqrt_pos.2 hb) hh)
  · exact fun s => slotWeight_nonneg O C h (key s)
  · exact fun s => actualSlotPathPrice O C a b h hb hh hO hC (key s)

end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.slotPrice_sum
#print axioms OriginalActualCompletePathMatrix948.actualSlotPathPrice
#print axioms OriginalActualCompletePathMatrix948.actualSlotPathAggregate
