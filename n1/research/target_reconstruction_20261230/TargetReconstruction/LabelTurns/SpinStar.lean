import TargetReconstruction.LabelTurns.Nodes
import TargetReconstruction.Current.StarFlows

/-!
The spin matrices preserve null fields and commute with the adjoint up to the plane sign.
We reflect the angular flux face by face and use the one-point identity to remove the
scalar term in each limit.
-/

namespace TargetReconstruction.LabelTurns
open Complex MeasureTheory Filter Paper Function Cone Words
open scoped Topology ComplexConjugate
open Flux.Jump (ins move_ins)
open Turn Turn.Frame
open Current.StarFlows (reflect_face mirror_cons)
noncomputable section

namespace SpinStar

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Fin 4 → Fin 4 → V} {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}
  {k : ℕ} {x : Fin k → Space}

private lemma moveEven (E : QuarterAngles o G) {w : V} (hw : o.par w = w)
    (p : Space) (j : Fin (k+1)) (u : Fin k → V) (hx : Injective (ins j p x)) :
    G _ (ins j p x) (ins j w u) = G _ (Fin.cons p x) (Fin.cons w u) := by
  induction j using Fin.induction with
  | zero => simp [ins]
  | succ i ih =>
    have hi : Injective (ins i.castSucc p x) := by
      rw [← move_ins]
      exact hx.comp (Equiv.swap _ _).injective
    have sw {A : Type} (a : A) (b : Fin k → A) :
        ins i.castSucc a b ∘ Equiv.swap i.castSucc i.succ = ins i.succ a b := by
      rw [← move_ins]
      funext m
      simp
    have h := E.even _ i.castSucc i.succ rfl (ins i.castSucc w u) _ hi (by simp [ins, hw])
    rw [sw, sw] at h
    exact h.trans (ih hi)

private lemma evenRep (L : TurnLaws o G T S n) (μ ν : Fin 4) :
    ∃ w, o.par w = w ∧ IsNull G (w - T μ ν) := by
  have h : IsNull G (o.par (T μ ν) - T μ ν) := L.even μ ν
  refine ⟨(2 : ℂ)⁻¹ • (o.par (T μ ν) + T μ ν), by simp [twice, add_comm], ?_⟩
  intro m j u y hy
  rw [show (2 : ℂ)⁻¹ • (o.par (T μ ν) + T μ ν) - T μ ν =
      (2 : ℂ)⁻¹ • (o.par (T μ ν) - T μ ν) by module,
    MultilinearMap.map_update_smul, h m j u y hy, smul_zero]

private def ε (μ : Fin 4) : ℂ := if μ = 3 then -1 else 1

private lemma reflectStress (E : QuarterAngles o G) (R : Reflects o G)
    (L : TurnLaws o G T S n) (hx : Injective x) (u : Fin k → V)
    {p : Space} (hp : p ∉ Set.range x) (μ ν : Fin 4) :
    conj (G _ (Fin.cons p x) (Fin.cons (T μ ν) u)) =
      (ε μ * ε ν) * G _ (Fin.cons (flip p) (mirror flip x))
        (Fin.cons (T μ ν) (mirror o.star u)) := by
  have hi := Fin.cons_injective_of_injective hp hx
  have hm := flipInj hi
  have h : conj (G _ (Fin.cons p x) (Fin.cons (T μ ν) u)) =
      G _ (mirror flip (Fin.cons p x)) (mirror o.star (Fin.cons (T μ ν) u)) :=
    R _ _ _ hi
  rw [mirror_cons] at hm
  rw [mirror_cons, mirror_cons] at h
  obtain ⟨w, hw, he⟩ := evenRep L μ ν
  have hs := eqSlot (L.star μ ν) hm (Fin.last k) (ins (Fin.last k) w (mirror o.star u))
  rw [MultilinearMap.map_update_smul, smul_eq_mul, ← eqSlot he hm] at hs
  simp only [ins, Fin.update_insertNth] at hs
  have hf : Injective (Fin.cons (flip p) (mirror flip x)) := by
    refine Fin.cons_injective_of_injective ?_ (flipInj hx)
    rintro ⟨j, hj⟩
    exact hp ⟨j.rev, (show LeftInverse flip flip from flip2).injective hj⟩
  have e := eqSlot he hf 0 (Fin.cons w (mirror o.star u))
  simp only [Fin.update_cons_zero] at e
  rw [h, hs, moveEven E hw _ _ _ hm, e]
  rfl

private def current (G : Points V) (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4)
    (x : Fin k → Space) (u : Fin k → V) (c : Space) (μ : Fin 4) (p : Space) : ℂ :=
  ((p - c) ρ : ℂ) * G _ (Fin.cons p x) (Fin.cons (T μ σ) u) -
  ((p - c) σ : ℂ) * G _ (Fin.cons p x) (Fin.cons (T μ ρ) u)

private lemma reflectCurrent (E : QuarterAngles o G) (R : Reflects o G)
    (L : TurnLaws o G T S n) (hx : Injective x) (u : Fin k → V)
    (c : Space) {p : Space} (hp : p ∉ Set.range x) (ρ σ μ : Fin 4) :
    conj (current G T ρ σ x u c μ p) =
      ε μ * (sign ρ σ : ℂ) *
        current G T ρ σ (mirror flip x) (mirror o.star u) (flip c) μ (flip p) := by
  have coord (i : Fin 4) : ((p - c) i : ℂ) = ε i * ((flip p - flip c) i : ℂ) := by
    by_cases h : i = 3 <;> simp [ε, flip_coord, h]
    ring
  have plane : (sign ρ σ : ℂ) = ε ρ * ε σ := by
    unfold sign ε
    split_ifs <;> simp
  simp only [current, map_sub, map_mul, Complex.conj_ofReal, reflectStress E R L hx u hp]
  rw [coord ρ, coord σ, plane]
  ring

private lemma reflectFlux (E : QuarterAngles o G) (R : Reflects o G)
    (L : TurnLaws o G T S n) (hx : Injective x) (u : Fin k → V)
    (c : Space) (ρ σ : Fin 4) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, conj (fluxOut (current G T ρ σ x u c) c r) =
      (sign ρ σ : ℂ) * fluxOut
        (current G T ρ σ (mirror flip x) (mirror o.star u) (flip c)) (flip c) r := by
  filter_upwards [avoid x c, self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  unfold fluxOut
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  obtain ⟨f, hf, hface⟩ := reflect_face μ r
  let U := current G T ρ σ x u c μ
  let W := current G T ρ σ (mirror flip x) (mirror o.star u) (flip c) μ
  change conj (∫ z in cube r, U (c + face μ r z) - U (c + face μ (-r) z)) =
    (sign ρ σ : ℂ) * ∫ z in cube r, W (flip c + face μ r z) - W (flip c + face μ (-r) z)
  conv_rhs => rw [← hf, ← integral_const_mul]
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e (t : ℝ) (ht : |t| = r) : conj (U (c + face μ t z)) =
      ε μ * (sign ρ σ : ℂ) * W (flip c + face μ (if μ = 3 then -t else t) (f z)) := by
    rw [← hface]
    exact reflectCurrent E R L hx u c (hr μ t ht z) ρ σ μ
  dsimp only
  rw [map_sub, e r (abs_of_pos hr'), e (-r) (by rw [abs_neg, abs_of_pos hr'])]
  by_cases h : μ = 3 <;> simp only [ε, h, if_true, if_false, neg_neg] <;> ring

private lemma nullFlux (hx : Injective x) (u : Fin k → V)
    (i : Fin k) (hv : IsNull G (u i)) (ρ σ : Fin 4) (T : Fin 4 → Fin 4 → V) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, fluxOut (current G T ρ σ x u (x i)) (x i) r = 0 := by
  filter_upwards [avoid x (x i), self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  have zero (v : V) {p : Space} (hp : p ∉ Set.range x) :
      G _ (Fin.cons p x) (Fin.cons v u) = 0 := by
    have h := hv _ i.succ (Fin.cons v u) _ (Fin.cons_injective_of_injective hp hx)
    let w : Fin (k+1) → V := Fin.cons v u
    have hw : w i.succ = u i := by simp [w]
    rw [← hw, update_eq_self] at h
    exact h
  unfold fluxOut
  refine Finset.sum_eq_zero fun μ _ => ?_
  have h (t : ℝ) (ht : |t| = r) (z : Face) :
      current G T ρ σ x u (x i) μ (x i + face μ t z) = 0 := by
    simp only [current, zero _ (hr μ t ht z), mul_zero, sub_zero]
  unfold face at h
  simp only [h r (abs_of_pos hr'), h (-r) (by rw [abs_neg, abs_of_pos hr']),
    sub_zero, integral_zero]

private def charge (G : Points V) (S : Fin 4 → Fin 4 → V → V)
    (n : Fin 4 → Fin 4 → V → ℂ) (ρ σ : Fin 4) (x : Fin (k+1) → Space)
    (u : Fin (k+1) → V) (i : Fin (k+1)) : ℂ :=
  G _ x (update u i (S ρ σ (u i))) +
    n ρ σ (u i) * G k (x ∘ i.succAbove) (u ∘ i.succAbove)

private lemma chargeOne (E : QuarterAngles o G) (L : TurnLaws o G T S n)
    (ρ σ : Fin 4) (x : Fin 1 → Space) (v : V) (i : Fin 1) :
    charge G S n ρ σ x (fun _ => v) i = n ρ σ v := by
  have h : update (fun _ => v) i (S ρ σ v) = fun _ => S ρ σ v := by
    funext j
    rw [Subsingleton.elim j i, update_self]
  simp only [charge, h, L.mean, E.empty, zero_add, mul_one]

private lemma nullCharge (L : TurnLaws o G T S n) (ρ σ : Fin 4)
    {x : Fin (k+1) → Space} (hx : Injective x) (u : Fin (k+1) → V)
    (i : Fin (k+1)) (hv : IsNull G (u i)) :
    charge G S n ρ σ x u i = 0 :=
  tendsto_nhds_unique (L.spin ρ σ k i u x hx)
    (tendsto_const_nhds.congr' ((nullFlux hx u i hv ρ σ T).mono fun _ h => h.symm))

lemma preservesNull (E : QuarterAngles o G) (L : TurnLaws o G T S n)
    (ρ σ : Fin 4) (v : V) (hv : IsNull G v) : IsNull G (S ρ σ v) := by
  have hn : n ρ σ v = 0 :=
    (chargeOne E L ρ σ 0 v 0).symm.trans
      (nullCharge L ρ σ (injective_of_subsingleton (0 : Fin 1 → Space)) (fun _ => v) 0 hv)
  intro m i u y hy
  cases m with
  | zero => exact Fin.elim0 i
  | succ k =>
    have h := nullCharge L ρ σ hy (update u i v) i (by simpa)
    simpa only [charge, update_self, update_idem, hn, zero_mul, add_zero] using h

private lemma reflectCharge (E : QuarterAngles o G) (R : Reflects o G)
    (L : TurnLaws o G T S n) (ρ σ : Fin 4) {x : Fin (k+1) → Space}
    (hx : Injective x) (u : Fin (k+1) → V) (i : Fin (k+1)) :
    conj (charge G S n ρ σ x u i) =
      (sign ρ σ : ℂ) * charge G S n ρ σ (mirror flip x) (mirror o.star u) i.rev := by
  have h := L.spin ρ σ k i u x hx
  have h' := L.spin ρ σ k i.rev (mirror o.star u) (mirror flip x) (flipInj hx)
  have c : mirror flip x i.rev = flip (x i) := by simp [mirror]
  rw [c] at h'
  exact tendsto_nhds_unique
    ((continuous_star.continuousAt.tendsto.comp h).congr' (reflectFlux E R L hx u (x i) ρ σ))
    (h'.const_mul (sign ρ σ : ℂ))

private lemma mirrorUpdate (u : Fin k → V) (i : Fin k) (v : V) :
    mirror o.star (update u i v) = update (mirror o.star u) i.rev (o.star v) := by
  funext j
  by_cases h : j = i.rev
  · simp [h, mirror]
  have e : j.rev ≠ i := fun g => h (by rw [← g, Fin.rev_rev])
  simp [mirror, h, e]

private lemma mirrorRest {A B : Type} (f : A → B) (u : Fin (k+1) → A) (i : Fin (k+1)) :
    mirror f (u ∘ i.succAbove) = mirror f u ∘ i.rev.succAbove := by
  funext j
  simp only [mirror, comp_apply, Fin.succAbove_rev_left, Fin.rev_rev]

private lemma reflectSlot (E : QuarterAngles o G) (R : Reflects o G)
    (L : TurnLaws o G T S n) (ρ σ : Fin 4) {x : Fin (k+1) → Space}
    (hx : Injective x) (u : Fin (k+1) → V) (i : Fin (k+1)) :
    G _ (mirror flip x) (update (mirror o.star u) i.rev (o.star (S ρ σ (u i)))) =
      (sign ρ σ : ℂ) * G _ (mirror flip x)
        (update (mirror o.star u) i.rev (S ρ σ (o.star (u i)))) := by
  have hn : conj (n ρ σ (u i)) = (sign ρ σ : ℂ) * n ρ σ (o.star (u i)) := by
    have h := reflectCharge E R L ρ σ (injective_of_subsingleton (0 : Fin 1 → Space))
      (fun _ => u i) 0
    rw [chargeOne E L, show mirror o.star (fun _ : Fin 1 => u i) = fun _ => o.star (u i)
      from rfl, chargeOne E L] at h
    exact h
  have reflect {m : ℕ} {y : Fin m → Space} (hy : Injective y) (w : Fin m → V) :
      conj (G m y w) = G m (mirror flip y) (mirror o.star w) := R _ _ _ hy
  have h := reflectCharge E R L ρ σ hx u i
  unfold charge at h
  rw [map_add, map_mul, reflect hx, mirrorUpdate, hn,
    reflect (hx.comp Fin.succAbove_right_injective), mirrorRest, mirrorRest,
    show mirror o.star u i.rev = o.star (u i) by simp [mirror],
    mul_add, mul_assoc] at h
  exact add_right_cancel h

lemma respectsStar (E : QuarterAngles o G) (R : Reflects o G) (L : TurnLaws o G T S n)
    (ρ σ : Fin 4) (v : V) :
    IsNull G (o.star (S ρ σ v) - (sign ρ σ : ℂ) • S ρ σ (o.star v)) := by
  intro m i u y hy
  cases m with
  | zero => exact Fin.elim0 i
  | succ k =>
    have h := reflectSlot E R L ρ σ (flipInj hy) (update (mirror o.star u) i.rev v) i.rev
    have e : mirror flip (mirror flip y) = y := by funext j; simp [mirror]
    have replace (w : V) :
        G _ y (update (mirror o.star (mirror o.star u)) i w) = G _ y (update u i w) := by
      apply eqG hy
      intro j
      by_cases hj : j = i
      · subst j
        rw [update_self, update_self]
        exact Same.refl _
      simp only [update_of_ne hj, mirror, Fin.rev_rev]
      exact E.star_star _
    rw [MultilinearMap.map_update_sub, MultilinearMap.map_update_smul, smul_eq_mul, sub_eq_zero]
    simpa only [e, update_self, mirrorUpdate, Fin.rev_rev, update_idem, replace] using h

end SpinStar

theorem spinStarNode : SpinStarNode := by
  intro V _ _ o G T S n E R L
  exact ⟨SpinStar.preservesNull E L, SpinStar.respectsStar E R L⟩

end
end TargetReconstruction.LabelTurns
