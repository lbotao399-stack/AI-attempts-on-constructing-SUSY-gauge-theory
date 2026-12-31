import TargetReconstruction.AlgebraFromLower.StarA

/-! Conservation, parity and the limiting flux of the adjoint current. -/

namespace TargetReconstruction.LowerAlgebra
open Complex Filter Function Paper
open scoped Topology ComplexConjugate
open Cone.Words (Same same_iff eqG eqSlot twice right mirror flipInj mirUpdate)
open Cone.Variation (slide slideInj orient mirrorSlide mirrorTwice)
open LabelTurns (Reflects)
noncomputable section

namespace A_Star

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {d : Fin 4 → V →ₗ[ℂ] V} {J : Fin 4 → V} {D : V →ₗ[ℂ] V}
  {k : ℕ} {x : Fin k → Space}

private theorem starSame (E : QuarterAngles o G) {a b : V} (h : Same G a b) :
    Same G (o.star a) (o.star b) := by
  simpa only [Same, map_sub] using E.null_star _ h

theorem starPar (E : QuarterAngles o G) (v : V) :
    Same G (o.star (o.par v)) (o.par (o.star v)) := by
  have h : IsConj (-1) (-1) := by
    ext i j
    simp [Matrix.one_apply, apply_ite]
  exact E.star_rot _ _ _ _ right h h v

/-- The parity of the adjoint variation gives the reflected variation at the marked slot. -/
theorem adjHit (E : QuarterAngles o G) (F : Cone.Flows o G d J D) (v : V) :
    Same G (o.par (o.adjointVariation D v)) (o.star (D (o.star v))) := by
  have a := (starPar E (o.par v)).symm
  rw [twice] at a
  have b : Same G (D (o.par (o.star (o.par v)))) (D (o.star v)) := by
    simpa only [Same, map_sub] using LabelTurns.Laws.null (o := o) (D := D) F.flux _ a
  have c : Same G (o.par (D (o.star (o.par v)))) (-D (o.par (o.star (o.par v)))) := by
    simpa only [Same, sub_neg_eq_add] using LabelTurns.Laws.odd E F.odd (D := D) F.flux (o.star (o.par v))
  have h := (starPar E _).symm.trans (starSame E (c.trans b.neg))
  simpa only [Ops.adjointVariation, LinearMap.neg_apply, LinearMap.comp_apply, map_neg, neg_neg] using h.neg

private theorem reflectHit (E : QuarterAngles o G) (R : Reflects o G)
    (F : Cone.Flows o G d J D) (hx : Injective x) (u : Fin k → V) (i : Fin k) :
    G k x (Flux.hit o (o.adjointVariation D) i u) =
      conj (G k (mirror flip x) (Flux.hit o D i.rev (mirror o.star u))) := by
  rw [reflectG R (flipInj hx), mirrorTwice, ← LabelTurns.Laws.parG' E hx]
  apply eqG hx
  intro n
  simp only [comp_apply, mirror, Fin.rev_rev, Flux.hit, Fin.rev_lt_rev, Fin.rev_inj]
  rcases lt_trichotomy n i with h | rfl | h
  · simp only [h, not_lt.mpr h.le, h.ne, if_true, if_false, twice]
    exact Same.symm (E.star_star _)
  · simp only [lt_self_iff_false, if_false, if_true]
    exact adjHit E F _
  · simp only [h, not_lt.mpr h.le, h.ne', if_true, if_false]
    exact (Same.trans (starSame E (starPar E _).symm) (E.star_star _)).symm

theorem adjFlux (E : QuarterAngles o G) (R : Reflects o G) (F : Cone.Flows o G d J D)
    (k : ℕ) (u : Fin k → V) (x : Fin k → Space) (hx : Injective x) (i : Fin k) :
    Tendsto (fun r => boxFlux G (fun μ => o.star (J μ)) (x i) r x u) (𝓝[>] 0)
      (𝓝 (G k x (Flux.hit o (o.adjointVariation D) i u))) := by
  have h := F.flux k (mirror o.star u) (mirror flip x) (flipInj hx) i.rev
  rw [show mirror flip x i.rev = flip (x i) by simp [mirror]] at h
  rw [reflectHit E R F hx u i]
  exact (continuous_star.continuousAt.tendsto.comp h).congr' (reflectFlux E R F.odd hx u (x i))

/-- Reflect a single moving point and compare the two derivatives at zero. -/
private theorem starDerivative (E : QuarterAngles o G) (R : Reflects o G) (hd : Cone.Derives G d)
    (μ : Fin 4) (v : V) : Same G (o.star (d μ v)) ((orient μ : ℂ) • d μ (o.star v)) := by
  apply same_iff.mpr
  intro k i u x hx
  let z := mirror flip x
  let w := mirror o.star u
  have hz : Injective z := flipInj hx
  have eq (y : Fin k → Space) (hy : Injective y) (a : V) :
      conj (G k y (update w i.rev a)) = G k (mirror flip y) (update u i (o.star a)) := by
    rw [reflectG R hy, mirUpdate, Fin.rev_rev]
    apply eqG (flipInj hy)
    intro n
    by_cases hn : n = i
    · rw [hn, update_self, update_self]
      exact Same.refl _
    simp only [update_of_ne hn, w, mirror, Fin.rev_rev]
    exact E.star_star _
  have h : HasDerivAt (fun t => conj (G k (slide z i.rev μ t) (update w i.rev v)))
      (conj (G k z (update w i.rev (d μ v)))) 0 :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (hd μ v k i.rev w z hz)
  rw [eq z hz, show mirror flip z = x from mirrorTwice x] at h
  have hh : HasDerivAt (fun t => G k (slide x i μ (orient μ * t)) (update u i (o.star v)))
      (G k x (update u i (o.star (d μ v)))) 0 := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [slideInj hz i.rev μ] with t ht
    rw [eq _ ht, mirrorSlide, Fin.rev_rev, show mirror flip z = x from mirrorTwice x]
  have hb : HasDerivAt (fun t : ℝ => orient μ * t) (orient μ) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (orient μ)
  rw [MultilinearMap.map_update_smul, smul_eq_mul, ← Complex.real_smul]
  exact hh.unique ((hd μ (o.star v) k i u x hx).scomp_of_eq (0:ℝ) hb (by simp))

/-- The time derivative and its coefficient both change sign. -/
theorem adjConserved (E : QuarterAngles o G) (R : Reflects o G)
    (hd : Cone.Derives G d) (F : Cone.Flows o G d J D) :
    IsNull G (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (o.star (J μ))) := by
  intro k i u x hx
  have h := E.null_star _ F.conserved k i u x hx
  rw [map_sum, MultilinearMap.map_update_sum] at h
  rw [MultilinearMap.map_update_sum, ← h]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smulₛₗ, MultilinearMap.map_update_smul, MultilinearMap.map_update_smul,
    eqSlot (starDerivative E R hd μ (J μ)) hx, MultilinearMap.map_update_smul]
  by_cases hm : μ = 3 <;> simp [orient, hm]

end A_Star

theorem starNode : StarNode := by
  intro V _ _ o G d J D E hd F
  have R := LabelTurns.reflectNode V o G E
  refine ⟨⟨?_, F.conserved, F.flux, LabelTurns.Laws.odd E F.odd (D := D) F.flux⟩,
    ⟨?_, A_Star.adjConserved E R hd F, A_Star.adjFlux E R F, ?_⟩⟩
  · intro μ
    rw [F.odd, ← sub_neg_eq_add]
    exact Same.refl _
  · intro μ
    simpa only [Same, F.odd, map_neg, sub_neg_eq_add] using (A_Star.starPar E (J μ)).symm
  · intro v
    change IsNull G (o.par (o.adjointVariation D v) + -o.star (D (o.star (o.par (o.par v)))))
    rw [twice, ← sub_eq_add_neg]
    exact A_Star.adjHit E F v

end
end TargetReconstruction.LowerAlgebra
