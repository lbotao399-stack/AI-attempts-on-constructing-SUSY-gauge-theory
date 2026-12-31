import TargetReconstruction.FluxInputs.Points
import TargetReconstruction.Derivative.Tube
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

abbrev ins {A : Type} (i : Fin (k+1)) (x : A) (v : Fin k → A) :=
  i.insertNth (α := fun _ => A) x v

/-- Parity is an involution. -/
theorem twice (o : Ops V) (v : V) : o.par (o.par v) = v := by
  change (o.rot (-1,-1) * o.rot (-1,-1)) v = v
  rw [← map_mul, Prod.mk_mul_mk, neg_mul_neg, one_mul]
  exact congrArg (fun f : Module.End ℂ V => f v) (map_one o.rot)

/-- The adjacent swap transports an update to the other index. -/
theorem swap_update {A : Type} (i j : Fin k) (v : Fin k → A) (x : A) :
    update v i x ∘ Equiv.swap i j = update (v ∘ Equiv.swap i j) j x := by
  funext n
  by_cases h : n = j
  · simp [h]
  · have ne : Equiv.swap i j n ≠ i := fun e => h ((Equiv.swap i j).injective (e.trans (by simp)))
    simp [h, ne]

/-- Passing an odd field across an arbitrary left neighbour applies parity. -/
theorem cross (E : Euclidean o G) (i j : Fin k) (h : i.val + 1 = j.val)
    (v : Fin k → V) (y : Fin k → Space) (hy : Injective y) (hj : o.par (v j) = -v j) :
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) = G k y (update v i (o.par (v i))) := by
  have ne : j ≠ i := by omega
  have a := E.even k i j h (update v i (v i + o.par (v i))) y hy
    (by simp [twice, add_comm])
  have b := E.odd k i j h (update v i (v i - o.par (v i))) y hy
    (by simp [twice]) (by simpa [ne] using hj)
  have e : update (v ∘ Equiv.swap i j) j (v i) = v ∘ Equiv.swap i j := by
    simp
  rw [swap_update, MultilinearMap.map_update_add, MultilinearMap.map_update_add, e,
    update_eq_self] at a
  rw [swap_update, MultilinearMap.map_update_sub, MultilinearMap.map_update_sub, e,
    update_eq_self] at b
  linear_combination (a + b) / 2

/-- Moving the inserted entry right by one position is a swap. -/
theorem move_ins {A : Type} (i : Fin k) (x : A) (v : Fin k → A) :
    ins i.succ x v ∘ Equiv.swap i.castSucc i.succ = ins i.castSucc x v := by
  funext n
  rcases Fin.eq_self_or_eq_succAbove i.castSucc n with rfl | ⟨m,rfl⟩
  · simp [ins]
  simp only [comp_apply, ins, Fin.insertNth_apply_succAbove]
  suffices Equiv.swap i.castSucc i.succ (i.castSucc.succAbove m) = i.succ.succAbove m by
    rw [this, Fin.insertNth_apply_succAbove]
  rcases lt_trichotomy m i with h|rfl|h
  · rw [Fin.succAbove_castSucc_of_lt _ _ h, Fin.succAbove_succ_of_le _ _ h.le,
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective _ |>.ne h.ne)
          (Fin.castSucc_lt_succ_iff.mpr h.le).ne]
  · simp
  · rw [Fin.succAbove_castSucc_of_le _ _ h.le, Fin.succAbove_succ_of_lt _ _ h,
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_succ_iff.mpr h.le).ne'
          (Fin.succ_injective _ |>.ne h.ne')]

def pre (o : Ops V) (j : Fin (k+1)) (v : Fin k → V) (m : Fin k) :=
  if m.val < j.val then o.par (v m) else v m

/-- The parity factors before an insertion are exactly the factors from statistics. -/
theorem move_all (E : Euclidean o G) {J : V} (hJ : o.par J = -J) (x : Space)
    (y : Fin k → Space) (j : Fin (k+1)) (v : Fin k → V) (hy : Injective (ins j x y)) :
    G (k+1) (ins j x y) (ins j J v) =
    G (k+1) (Fin.cons x y) (Fin.cons J (pre o j v)) := by
  induction j using Fin.induction generalizing v with
  | zero => simp [ins, show pre o 0 v = v by ext; simp [pre]]
  | succ i ih =>
    let w := update v i (o.par (v i))
    have hi : ins i.succ J w i.castSucc = o.par (v i) := by
      simp [ins,w]
    have h : update (ins i.succ J w) i.castSucc (o.par (ins i.succ J w i.castSucc)) =
        ins i.succ J v := by
      rw [hi, twice]
      funext n
      rcases Fin.eq_self_or_eq_succAbove i.succ n with rfl|⟨m,rfl⟩
      · simp [ins, (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne']
      · by_cases hm : m = i
        · subst m
          simpa using (Fin.insertNth_apply_succAbove (α := fun _ => V) i.succ J v i).symm
        · have hn : i.succ.succAbove m ≠ i.castSucc :=
            by simpa using (show Injective i.succ.succAbove from Fin.succAbove_right_injective).ne hm
          simp [hn, ins, w]
    have eq := cross E i.castSucc i.succ rfl (ins i.succ J w) _ hy (by simp [ins, hJ])
    rw [h, move_ins, move_ins] at eq
    have e : pre o i.castSucc w = pre o i.succ v := by
      funext m
      by_cases hm : m = i
      · simp [hm, pre, w]
      have hm' := Fin.val_ne_of_ne hm
      simp only [pre, w, update_of_ne hm, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    rw [← eq, ih w (by rw [← move_ins]; exact hy.comp (Equiv.swap _ _).injective), e]

/-- Applying the prefix twice cancels it. -/
theorem hit_pre (D : V →ₗ[ℂ] V) (i : Fin k) (v : Fin k → V) :
    hit o D i (pre o i.castSucc v) = update v i (D (v i)) := by
  funext n
  by_cases h : n = i
  · simp [hit, h, pre]
  simp only [hit, h, pre, Fin.lt_def, Fin.val_castSucc, update_of_ne h]
  split <;> simp_all [twice]

/-- The right insertion contributes a further parity at the distinguished label. -/
theorem pre_right (o : Ops V) (i : Fin k) (v : Fin k → V) :
    pre o i.succ (update v i (o.par (v i))) = pre o i.castSucc v := by
  funext n
  by_cases h : n = i
  · simp [pre, h, twice]
  have hn := Fin.val_ne_of_ne h
  simp only [pre, update_of_ne h, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | rfl | omega


end TargetReconstruction.Flux.Jump
end
