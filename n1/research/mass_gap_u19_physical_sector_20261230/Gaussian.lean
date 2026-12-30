import PhysicalSector.Pairs

/-! Seven exact cancellations on the real boundary of the four-point tube. -/

noncomputable section
open MeasureTheory GoT LatticeGap LatticeGap.Zero
open scoped InnerProductSpace
namespace PhysicalSector

theorem cancel_seven (x : Fin 7 → E4) (y : Fin 4 → E4)
    (A B C D : E4 → E4 → E4 → ℂ) (p : Fin 4 → Fin 4 → E4 → E4 → ℂ)
    (hp : ∀ i j u v z, p i j (u+z) (v+z) = p i j u v) :
    differences (shifts x) (fun t =>
        p 0 1 (t 0) (t 1) * p 2 3 (t 2) (t 3) +
        p 0 2 (t 0) (t 2) * p 1 3 (t 1) (t 3) +
        p 0 3 (t 0) (t 3) * p 1 2 (t 1) (t 2) +
        A (t 1) (t 2) (t 3) + B (t 0) (t 2) (t 3) +
        C (t 0) (t 1) (t 3) + D (t 0) (t 1) (t 2)) y = 0 := by
  have a := differences_zero (a := ![x 0,0,0,0]) (l := shifts x)
    (by simp only [shifts, List.mem_cons, true_or, or_true])
    (g := fun t => A (t 1) (t 2) (t 3)) (fun t => by
      change A (t 1 + 0) (t 2 + 0) (t 3 + 0) = _
      simp only [add_zero]) y
  have b := differences_zero (a := ![0,x 1,0,0]) (l := shifts x)
    (by simp only [shifts, List.mem_cons, true_or, or_true])
    (g := fun t => B (t 0) (t 2) (t 3)) (fun t => by
      change B (t 0 + 0) (t 2 + 0) (t 3 + 0) = _
      simp only [add_zero]) y
  have c := differences_zero (a := ![0,0,x 2,0]) (l := shifts x)
    (by simp only [shifts, List.mem_cons, true_or, or_true])
    (g := fun t => C (t 0) (t 1) (t 3)) (fun t => by
      change C (t 0 + 0) (t 1 + 0) (t 3 + 0) = _
      simp only [add_zero]) y
  have d := differences_zero (a := ![0,0,0,x 3]) (l := shifts x)
    (by simp only [shifts, List.mem_cons, true_or, or_true])
    (g := fun t => D (t 0) (t 1) (t 2)) (fun t => by
      change D (t 0 + 0) (t 1 + 0) (t 2 + 0) = _
      simp only [add_zero]) y
  have e := differences_zero (a := ![x 4,x 4,0,0]) (l := shifts x)
    (by simp only [shifts, List.mem_cons, true_or, or_true])
    (g := fun t => p 0 1 (t 0) (t 1) * p 2 3 (t 2) (t 3)) (fun t => by
      change p 0 1 (t 0 + x 4) (t 1 + x 4) * p 2 3 (t 2 + 0) (t 3 + 0) = _
      rw [hp, add_zero, add_zero]) y
  have f := differences_zero (a := ![x 5,0,x 5,0]) (l := shifts x)
    (by simp only [shifts, List.mem_cons, true_or, or_true])
    (g := fun t => p 0 2 (t 0) (t 2) * p 1 3 (t 1) (t 3)) (fun t => by
      change p 0 2 (t 0 + x 5) (t 2 + x 5) * p 1 3 (t 1 + 0) (t 3 + 0) = _
      rw [hp, add_zero, add_zero]) y
  have g := differences_zero (a := ![x 6,0,0,x 6]) (l := shifts x)
    (by simp only [shifts, List.mem_cons, true_or, or_true])
    (g := fun t => p 0 3 (t 0) (t 3) * p 1 2 (t 1) (t 2)) (fun t => by
      change p 0 3 (t 0 + x 6) (t 3 + x 6) * p 1 2 (t 1 + 0) (t 2 + 0) = _
      rw [hp, add_zero, add_zero]) y
  simp only [differences_add, a, b, c, d, e, f, g, add_zero]

variable {T : Theory}

/-- The ordered vacuum word in exactly the boundary convention of `Continues`. -/
def moment (T : Theory) (V : Fin 4 → T.L) (h : Fin 4 → Test) : ℂ :=
  mean T (List.ofFn fun j => T.field (V j) (h j)).prod

theorem gaussian_boundary (W : Wightman T) (G : GaussFour T) {V : Fin 4 → T.L}
    (hV : ∀ j, V j ∈ T.dim 6) (h : Fin 4 → Test) (hh : ∀ j, HasCompactSupport (h j))
    (x : Fin 7 → E4) (y : Fin 4 → E4) :
    differences (shifts x) (fun t => moment T V (moved h t)) y = 0 := by
  let A (j : Fin 4) (u : E4) := T.field (V j) (mv u (h j))
  let B (j : Fin 4) (u : E4) := centred T (V j) (mv u (h j))
  let m (j : Fin 4) := mean T (T.field (V j) (h j))
  let p (i j : Fin 4) (u v : E4) := mean T (B i u * B j v)
  have hp (i j : Fin 4) (u v z : E4) : p i j (u+z) (v+z) = p i j u v := by
    unfold p B
    rw [mv_add, mv_add, centred_pair W]
  have e := cancel_seven x y
    (fun u v w => mean T (m 0 • (A 1 u * A 2 v * A 3 w)))
    (fun u v w => mean T (m 1 • (B 0 u * A 2 v * A 3 w)))
    (fun u v w => mean T (m 2 • (B 0 u * B 1 v * A 3 w)))
    (fun u v w => mean T (m 3 • (B 0 u * B 1 v * B 2 w))) p hp
  refine Eq.trans ?_ e
  refine congrArg (fun g => differences (shifts x) g y) (funext fun t => ?_)
  have g := G V hV (moved h t) fun j => mv_supp _ (hh j)
  change mean T (B 0 (t 0) * B 1 (t 1) * B 2 (t 2) * B 3 (t 3)) =
    p 0 1 (t 0) (t 1) * p 2 3 (t 2) (t 3) +
    p 0 2 (t 0) (t 2) * p 1 3 (t 1) (t 3) +
    p 0 3 (t 0) (t 3) * p 1 2 (t 1) (t 2) at g
  have eq := four_sub (T := T) (A 0 (t 0)) (A 1 (t 1)) (A 2 (t 2)) (A 3 (t 3))
  simp only [moment, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc]
  change mean T (A 0 (t 0) * A 1 (t 1) * A 2 (t 2) * A 3 (t 3)) = _
  refine eq.trans ?_
  dsimp only
  rw [← g]
  simp only [B, centred, moved, A, shifted_mean W, m]

#print axioms PhysicalSector.cancel_seven
#print axioms PhysicalSector.moment
#print axioms PhysicalSector.gaussian_boundary
end PhysicalSector
