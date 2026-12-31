import TargetReconstruction.Cone.Tools

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Words
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i j : Fin k}


theorem twice (o : Ops V) (v : V) : o.par (o.par v) = v := by
  change (o.rot (-1,-1) * o.rot (-1,-1)) v = v
  rw [← map_mul, Prod.mk_mul_mk, neg_mul_neg, one_mul]
  exact congrArg (fun f : Module.End ℂ V => f v) (map_one o.rot)

theorem centre (y : Space) : quaternion y = (-1 : SL2).val * quaternion y * (-1 : SL2).valᵀ := by
  simp

theorem right : RightAngle (-1) (-1) := by
  have e : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
  exact ⟨e, e, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply,h]⟩

/-- The central right angle fixes all points and applies parity to all labels. -/
theorem parG (E : RightAngles o G) (hx : Injective x) (u : Fin k → V) :
    G k x (o.par ∘ u) = G k x u := E.rotation k _ _ right x x hx (fun _ => centre _) u

theorem starPar (E : RightAngles o G) (v : V) : IsNull G (o.star (o.par v) - o.par (o.star v)) := by
  have h : IsConj (-1) (-1) := by
    ext i j
    simp [Matrix.one_apply, apply_ite]
  exact E.star_rot _ _ _ _ h h v

theorem eqSlot {v w : V} (h : IsNull G (v - w)) (hx : Injective x) (i : Fin k) (u : Fin k → V) :
    G k x (update u i v) = G k x (update u i w) := by
  simpa only [MultilinearMap.map_update_sub, sub_eq_zero] using h k i u x hx

/-- Replace labels by equal fields one slot at a time. -/
theorem eqG (hx : Injective x) {v : Fin k → V} (h : ∀ i, IsNull G (u i - v i)) :
    G k x u = G k x v := by
  have aux (s : Finset (Fin k)) : G k x (fun i => if i ∈ s then u i else v i) = G k x v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      refine Eq.trans ?_ ih
      let w (j : Fin k) := if j ∈ s then u j else v j
      have e : (fun j => if j ∈ insert i s then u j else v j) = update w i (u i) := by
        funext j; by_cases hj : j = i <;> simp [hj,w]
      have f : update w i (v i) = w := by simp [w,hi]
      rw [e, eqSlot (h i) hx, f]
  simpa using aux Finset.univ

/-- Small motions preserve distinctness for finitely many points. -/
theorem openInj (hx : Injective x) : ∀ᶠ y in 𝓝 x, Injective y := by
  simp only [Injective, eventually_all]
  intro i j
  by_cases e : i = j
  · exact Eventually.of_forall fun _ _ => e
  have h : Continuous (fun y : Fin k → Space => y i - y j) := by fun_prop
  filter_upwards [h.continuousAt.eventually_ne (sub_ne_zero.mpr (hx.ne e))] with y hy he
  exact (hy (sub_eq_zero.mpr he)).elim

theorem cont (E : RightAngles o G) (hx : Injective x) (u : Fin k → V) :
    ContinuousAt (fun y => G k y u) x :=
  (E.smooth k u).continuousOn.continuousAt (openInj hx)

theorem flip_coord (p : Space) (m : Fin 4) : flip p m = if m = 3 then -p m else p m := by
  by_cases h : m = 3
  · simp [h, flip]; ring
  · simp [flip,h]

@[simp] theorem flip2 (p : Space) : flip (flip p) = p := by
  ext i
  simp only [flip_coord]; split <;> simp

def mirror {A B : Type} (f : A → B) (u : Fin k → A) (i : Fin k) := f (u i.rev)

theorem flipInj (hx : Injective x) : Injective (mirror flip x) :=
  (show LeftInverse flip flip from flip2).injective.comp (hx.comp Fin.revPerm.injective)

theorem flipCont : Continuous (mirror (k := k) flip) := by
  unfold mirror flip
  fun_prop

def pack (u : Fin k → V) (x : Fin k → Space) : PWord V := List.ofFn fun i => (u i, x i)

omit [AddCommGroup V] [Module ℂ V] in
theorem unpack (w : PWord V) : pack (fun i => (w.get i).1) (fun i => (w.get i).2) = w :=
  List.ofFn_get w

omit [AddCommGroup V] [Module ℂ V] in
theorem inj (w : PWord V) (hw : Apart w) : Injective (fun i => (w.get i).2) := by
  have h : Apart (pack (fun i => (w.get i).1) (fun i => (w.get i).2)) := by rwa [unpack]
  simp only [Apart, places, pack, List.map_ofFn, comp_def, List.nodup_ofFn] at h
  exact h

/-- Evaluate a word built from indexed points and labels. -/
theorem corrPack (G : Points V) (u : Fin k → V) (x : Fin k → Space) :
    corr G (pack u x) = G k x u := by
  have h : ∀ n (e : n = k), G n (x ∘ Fin.cast e) (u ∘ Fin.cast e) = G k x u := by rintro _ rfl; rfl
  rw [← h _ (List.length_ofFn (f := fun i => (u i, x i)))]
  simp only [corr, pack, List.get_ofFn, comp_def]
  rfl

theorem revOf {A : Type} (v : Fin k → A) : (List.ofFn v).reverse = List.ofFn (fun i => v i.rev) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_reverse, List.getElem_ofFn]
  congr 1
  ext
  simp [Fin.rev]; omega

theorem reflPack (o : Ops V) (u : Fin k → V) (x : Fin k → Space) :
    refl o (pack u x) = pack (mirror o.star u) (mirror flip x) := by
  simp [refl,pack,List.map_ofFn,revOf,mirror,comp_def]

/-- Adjacent exchanges suffice to transport a property along any permutation. -/
theorem permute (P : (Fin k → Space) → Prop)
    (swap : ∀ x : Fin k → Space, Injective x → ∀ i j : Fin k, i.val + 1 = j.val →
      P (x ∘ Equiv.swap i j) → P x) (σ : Equiv.Perm (Fin k)) :
    ∀ x, Injective x → P (x ∘ σ) → P x := by
  cases k with
  | zero =>
    rw [Subsingleton.elim σ 1]
    exact fun _ _ h => h
  | succ k =>
    have h : σ ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction h using Submonoid.closure_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact fun x hx => swap x hx _ _ rfl
    | one => exact fun _ _ h => h
    | mul a b _ _ ha hb => exact fun x hx h => ha x hx (hb _ (hx.comp a.injective) h)

/-- A continuous identity stable under adjacent exchanges extends from decreasing times. -/
theorem extend (P : (Fin k → Space) → Prop)
    (ordered : ∀ x, StrictAnti (fun i => x i 3) → P x)
    (swap : ∀ x : Fin k → Space, Injective x → ∀ i j : Fin k, i.val + 1 = j.val →
      P (x ∘ Equiv.swap i j) → P x)
    (closed : ∀ x, Injective x → ∀ y : ℝ → Fin k → Space, Tendsto y (𝓝[>] 0) (𝓝 x) →
      (∀ᶠ t in 𝓝[>] 0, P (y t)) → P x) (hx : Injective x) : P x := by
  let y (t : ℝ) (i : Fin k) := x i + (t * i.val) • axis 3
  have ht : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous y := by unfold y; fun_prop
    simpa [y] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply closed x hx y ht
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, y t i 3 = y t j 3 → i = j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases h : x i 3 = x j 3
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) e
      simp [y,axis,h,ht.ne'] at e
      exact Fin.ext e
    have hc : Continuous (fun t => y t i 3 - y t j 3) := by unfold y; fun_prop
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hc.continuousAt.eventually_ne
      (show y 0 i 3 - y 0 j 3 ≠ 0 by simpa [y] using sub_ne_zero.mpr h))] with t h' eq
    exact (h' (sub_eq_zero.mpr eq)).elim
  filter_upwards [he, ht.eventually (openInj hx)] with t h hi
  let f (i : Fin k) := -(y t i 3)
  have hf : Injective f := fun _ _ e => h _ _ (neg_injective e)
  apply permute P swap (Tuple.sort f) _ hi
  apply ordered
  exact fun _ _ hij => neg_lt_neg_iff.mp ((Tuple.monotone_sort f).strictMono_of_injective
    (hf.comp (Tuple.sort f).injective) hij)

/-! Reversal transports both updates and adjacent exchanges. -/

theorem mirUpdate {A B : Type} (f : A → B) (w : Fin k → A) (i : Fin k) (v : A) :
    mirror f (update w i v) = update (mirror f w) i.rev (f v) := by
  funext n
  by_cases h : n = i.rev
  · simp [mirror,h]
  have hn : n.rev ≠ i := fun he => h (by rw [← he, Fin.rev_rev])
  simp [mirror,h,hn]

theorem mirSwap {A B : Type} (f : A → B) (w : Fin k → A) (i j : Fin k) :
    mirror f (w ∘ Equiv.swap i j) = mirror f w ∘ Equiv.swap j.rev i.rev := by
  funext n
  by_cases h : n = i.rev
  · simp [mirror,h]
  by_cases g : n = j.rev
  · simp [mirror,g]
  have hn : n.rev ≠ i := fun he => h (by rw [← he, Fin.rev_rev])
  have gn : n.rev ≠ j := fun he => g (by rw [← he, Fin.rev_rev])
  simp [mirror,Equiv.swap_apply_of_ne_of_ne g h, Equiv.swap_apply_of_ne_of_ne hn gn]

theorem swapUpdate {A : Type} (w : Fin k → A) (i j : Fin k) (v : A) :
    update w j v ∘ Equiv.swap i j = update (w ∘ Equiv.swap i j) i v := by
  funext n
  by_cases e : n = i
  · simp [e]
  have h : Equiv.swap i j n ≠ j := fun a => e ((Equiv.swap i j).injective (a.trans (by simp)))
  simp [e,h]

end Words
end
end TargetReconstruction.Cone
