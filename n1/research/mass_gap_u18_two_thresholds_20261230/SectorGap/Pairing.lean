import SectorGap.Boundary

/-!
# The three ordered pairings

Every pair is ordered internally, including the crossing pairing.
The boundary regularisation of pair (i,j) has gap (j-i)ε.
-/

noncomputable section

open scoped Topology
open Filter MeasureTheory Complex Set GoT LatticeGap

namespace SectorGap

def after (x y : Fin 4 → ℂ) : Prop :=
  0 < (y 0 - x 0).im ∧ ∑ s : Fin 3, (y s.succ - x s.succ).im ^ 2 < (y 0 - x 0).im ^ 2

theorem after.trans {x y z : Fin 4 → ℂ} (a : after x y) (b : after y z) : after x z := by
  let v (x y : Fin 4 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => (y i.succ - x i.succ).im
  have e (u w) : after u w ↔ ‖v u w‖ < (w 0 - u 0).im := by
    simp only [after, v, EuclideanSpace.norm_eq, WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]
    constructor
    · rintro ⟨h, h'⟩
      exact (Real.sqrt_lt' h).mpr h'
    · intro h
      have t := (Real.sqrt_nonneg _).trans_lt h
      exact ⟨t, (Real.sqrt_lt' t).mp h⟩
  have sum : v x z = v x y + v y z := by
    ext i
    simp [v]
  rw [e, sum]
  refine (norm_add_le _ _).trans_lt ((add_lt_add ((e _ _).mp a) ((e _ _).mp b)).trans_eq ?_)
  simp only [Complex.sub_im]
  ring

theorem ordered {z : ConfigC 4} (h : z ∈ tube 4) (i j : Fin 4) (lt : i < j) :
    after (z i) (z j) := by
  induction j using Fin.induction with
  | zero => omega
  | succ j ih =>
    have adj : after (z j.castSucc) (z j.succ) := h _ _ rfl
    by_cases e : i = j.castSucc
    · exact e.symm ▸ adj
    · have hij : i ≤ j.castSucc := Nat.le_of_lt_succ lt
      exact (ih (lt_of_le_of_ne hij e)).trans adj

theorem subpair {z : ConfigC 4} (h : z ∈ tube 4) {u : Fin 2 → Fin 4} (hu : u 0 < u 1) :
    z ∘ u ∈ tube 2 := by
  intro i j e
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  exact ordered h _ _ hu

/-- One pairing of four ordered points, with each of the two pairs in
the original order. -/
structure Pairing where
  e : (Fin 2 ⊕ Fin 2) ≃ Fin 4
  first : e (.inl 0) < e (.inl 1)
  second : e (.inr 0) < e (.inr 1)

namespace Pairing

def uncrossed : Pairing := ⟨finSumFinEquiv, by decide, by decide⟩

def crossing : Pairing :=
  ⟨finSumFinEquiv.trans (Equiv.swap 1 2), by decide, by decide⟩

def nested : Pairing :=
  ⟨(finSumFinEquiv.trans (Equiv.swap 1 2)).trans (Equiv.swap 2 3), by decide, by decide⟩

variable (P : Pairing)

def left (i : Fin 2) := P.e (.inl i)

def right (i : Fin 2) := P.e (.inr i)

def pair {α : Type*} (A B : (Fin 2 → α) → ℂ) (x : Fin 4 → α) :=
  A (x ∘ P.left) * B (x ∘ P.right)

/-- Reindex the product measure. No assertion about absolute convergence
at a coincident-time boundary point is needed. -/
theorem split (A B : ConfigR 2 → ℂ) (h : Tests 4) :
    (∫ x, P.pair A B x * weigh h x) =
      (∫ x, A x * weigh (h ∘ P.left) x) * ∫ x, B x * weigh (h ∘ P.right) x := by
  have e := volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => E4) P.e
  have s := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => E4)
  rw [← e.integral_comp', ← integral_prod_mul, ← Measure.volume_eq_prod, ← s.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have f (y : ConfigR 4) : weigh h y =
      weigh (h ∘ P.left) (y ∘ P.left) * weigh (h ∘ P.right) (y ∘ P.right) := by
    unfold weigh
    rw [← P.e.prod_comp, Fintype.prod_sum_type]
    rfl
  simp only [pair, f, left, right, Function.comp_def, MeasurableEquiv.piCongrLeft_apply_apply]
  change A (fun i => x (.inl i)) * B (fun i => x (.inr i)) *
    (weigh _ (fun i => x (.inl i)) * weigh _ (fun i => x (.inr i))) = _
  exact mul_mul_mul_comm _ _ _ _

theorem split_euclid (F G : TubeFun 2) (h : Tests 4) :
    probe euclid (P.pair F G) h =
      probe euclid F (h ∘ P.left) * probe euclid G (h ∘ P.right) :=
  P.split (fun x => F (euclid x)) (fun x => G (euclid x)) h

end Pairing

/-- Invariance under a common complex shift of the two time coordinates. -/
def TimeShift (F : TubeFun 2) : Prop :=
  ∀ {z : ConfigC 2}, z ∈ tube 2 → ∀ τ : ℂ,
    F (fun i μ => z i μ + if μ = 0 then τ else 0) = F z

theorem mix_timeShift {T : Theory} (W : Wightman T) {V : Fin 2 → T.L}
    {F : TubeFun 2} (c : Continues T V F) (b : E4) : TimeShift (mix b F) := by
  intro z hz τ
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg (_ * ·)
  have a := LatticeGap.Zero.inv W c 0 τ (shift_mem (step b ∘ s) hz)
  rw [← a]
  apply congrArg F
  funext i μ
  simp [shift]
  ring

def lag (u : Fin 2 → Fin 4) : ℝ := ((u 1).val : ℝ) - (u 0).val

def ray (u : Fin 2 → Fin 4) (ε : ℝ) (x : ConfigR 2) : ConfigC 2 :=
  fun i μ => (x i μ : ℂ) + if μ = 0 then (ε : ℂ) * I * (u i).val else 0

theorem ray_limit {F : TubeFun 2} {L : Tests 2 → ℂ} (d : Boundary F L) (tr : TimeShift F)
    (u : Fin 2 → Fin 4) (hu : u 0 < u 1) {h : Tests 4} (hh : ∀ j, HasCompactSupport (h j)) :
    Tendsto (fun ε => probe (ray u ε) F (h ∘ u)) (𝓝[>] 0) (𝓝 (L (h ∘ u))) := by
  have pos : 0 < lag u := sub_pos.mpr (by exact_mod_cast Fin.lt_def.mp hu)
  have t : Tendsto (fun ε : ℝ => ε * lag u) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have a : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using a.mul_const (lag u)
    · filter_upwards [self_mem_nhdsWithin] with ε he
      exact mul_pos he pos
  refine ((d.lim (h ∘ u) (fun j => hh (u j))).comp t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  apply integral_congr_ae
  refine Eventually.of_forall fun x => congrArg (· * weigh (h ∘ u) x) ?_
  have m : approach (ε * lag u) x ∈ tube 2 :=
    pt_mem x (by simpa [upper] using mul_pos (show 0 < ε from he) pos)
  rw [← tr m ((ε : ℂ) * I * (u 0).val)]
  apply congrArg F
  funext j μ
  by_cases hμ : μ = 0
  · fin_cases j <;> simp [approach, pt, hμ, ray, lag] <;> ring
  · simp [approach, pt, hμ, ray]

theorem Pairing.boundary (P : Pairing) {F G : TubeFun 2} {L M : Tests 2 → ℂ}
    (df : Boundary F L) (tf : TimeShift F) (dg : Boundary G M) (tg : TimeShift G) :
    Boundary (P.pair F G) (P.pair L M) := by
  have d {J : TubeFun 2} (dj : DifferentiableOn ℂ J (tube 2))
      (u : Fin 2 → Fin 4) (hu : u 0 < u 1) :
      DifferentiableOn ℂ (fun z : ConfigC 4 => J (z ∘ u)) (tube 4) := by
    refine dj.comp ?_ fun _ hz => subpair hz hu
    exact (differentiable_pi.mpr fun i => differentiable_apply (u i)).differentiableOn
  refine ⟨(d df.diff P.left P.first).mul (d dg.diff P.right P.second), fun h hh => ?_⟩
  refine ((ray_limit df tf P.left P.first hh).mul (ray_limit dg tg P.right P.second hh)).congr
    fun ε => ?_
  exact (P.split (fun x => F (ray P.left ε x)) (fun x => G (ray P.right ε x)) h).symm

end SectorGap

#print axioms SectorGap.Pairing.boundary
