import TargetReconstruction.LabelTurns.Nodes
import TargetReconstruction.Generator
import TargetReconstruction.Rotation.SplitFrame

/-!
Plane turns preserve null labels and intertwine the adjoint.
We differentiate scalar tests on a finite invariant space of initial labels.
Their values on a basis satisfy a linear ODE, first on the null subspace
and then on the whole space for the difference of the two adjoint tests.
-/

namespace TargetReconstruction.LabelTurns
open Matrix Complex Paper Rotation.Integration
open scoped ComplexConjugate
noncomputable section

namespace Plane
open Rotation.Split

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Fin 4 → Fin 4 → V} {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}
  {ρ σ : Fin 4} {a b : ℝ → SL2}

/-- The columns of the ODE are obtained by expanding the generator on a basis. -/
private lemma unique (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (D : V → V) (stable : ∀ w ∈ W, D w ∈ W) (F : ℝ → V →ₗ[ℂ] ℂ)
    (zero : ∀ w ∈ W, F 0 w = 0)
    (diff : ∀ t w, w ∈ W → HasDerivAt (fun s => F s w) (F t (D w)) t)
    (t : ℝ) (w : V) (hw : w ∈ W) : F t w = 0 := by
  let ι := Fin (Module.finrank ℂ W)
  let e := Module.finBasis ℂ W
  let f : ℝ → ι → ℂ := fun s i => F s (e i)
  let d : ι → W := fun i => ⟨D (e i), stable _ (e i).property⟩
  let L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    LinearMap.pi fun i => ∑ j, e.repr (d i) j • (LinearMap.proj j : (ι → ℂ) →ₗ[ℂ] ℂ)
  have expand (s : ℝ) (v : W) : F s v = ∑ j, e.repr v j * f s j := by
    simpa only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply, Submodule.subtype_apply, f]
      using congrArg ((F s).comp W.subtype) (e.sum_repr v).symm
  have df (s : ℝ) : HasDerivAt f (L (f s)) s := by
    apply hasDerivAt_pi.mpr
    intro i
    have eq : L (f s) i = F s (d i) := by
      rw [expand]
      simp [L, LinearMap.sum_apply]
    rw [eq]
    exact diff s _ (e i).property
  have sol : f = fun _ => 0 :=
    ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (t₀ := 0)
      (fun _ => L.toContinuousLinearMap.lipschitz.lipschitzOnWith)
      (fun s => ⟨df s, Set.mem_univ _⟩)
      (fun s => ⟨by rw [map_zero]; exact hasDerivAt_const s _, Set.mem_univ _⟩)
      (funext fun i => zero _ (e i).property)
  simpa [sol] using expand t ⟨w,hw⟩

private lemma sign_cases (ρ σ : Fin 4) : sign ρ σ = 1 ∨ sign ρ σ = -1 := by
  unfold sign
  split_ifs <;> norm_num

private lemma barCircle (ha : Circle a) : Circle (fun t => bar (a t)) where
  zero := by rw [ha.zero]; exact map_one (SpecialLinearGroup.map (starRingEnd ℂ))
  add s t := by rw [ha.add]; exact map_mul (SpecialLinearGroup.map (starRingEnd ℂ)) _ _
  unitary t := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => conj (m i j))
      (Matrix.mem_unitaryGroup_iff.mp (ha.unitary t))
    change (((a t).val.map conj) * star ((a t).val.map conj)) i j = _
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, apply_ite] using e
  diff i j := (ha.diff i j).star

private def reflected (ρ σ : Fin 4) (a : ℝ → SL2) (t : ℝ) := bar (a (sign ρ σ * t))

private lemma refCircle (ha : Circle a) : Circle (reflected ρ σ a) := by
  unfold reflected
  rcases sign_cases ρ σ with h|h
  · simpa [h] using barCircle ha
  · simpa [h] using (barCircle ha).neg

private def eps (i : Fin 4) : ℝ := if i = 3 then -1 else 1

private lemma flip_comp (x : Space) (i : Fin 4) : flip x i = eps i * x i := by
  by_cases hi : i = 3 <;> simp [eps,hi,flip]
  ring

private lemma refEntry (ρ σ i j : Fin 4) (t : ℝ) :
    eps i * (planar ρ σ (sign ρ σ * t) i j * eps j) = planar ρ σ t i j := by
  have co : Real.cos (sign ρ σ * t) = Real.cos t := by
    rcases sign_cases ρ σ with h|h <;> simp [h]
  have si : Real.sin (sign ρ σ * t) = sign ρ σ * Real.sin t := by
    rcases sign_cases ρ σ with h|h <;> simp [h]
  simp only [planar, co, si]
  split_ifs <;> subst_vars <;> simp [eps, sign] <;> split_ifs <;> ring

private lemma refTurns (ha : Circle a) (hb : Circle b)
    (ht : ∀ t, Turns (a t) (b t) (planar ρ σ t)) (t : ℝ) :
    Turns (reflected ρ σ b t) (reflected ρ σ a t) (planar ρ σ t) := by
  let s := sign ρ σ * t
  let R := fun x : Space => WithLp.toLp 2 (planar ρ σ s *ᵥ x.ofLp)
  have act : Acts (a s,b s) R := ⟨ha.unitary s, hb.unitary s, ht s⟩
  intro x
  refine Eq.trans ?_ (act.adj.2.2 x)
  congr 1
  ext i
  rw [flip_comp]
  change (planar ρ σ t *ᵥ x.ofLp) i = eps i * (planar ρ σ s *ᵥ (flip x).ofLp) i
  simp only [mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = eps i * (planar ρ σ s i j * flip x j)
  rw [flip_comp, ← refEntry ρ σ i j t]
  simp only [s, mul_assoc]


private def nullSpace (G : Points V) : Submodule ℂ V where
  carrier := {v | IsNull G v}
  zero_mem' := by
    intro k i u x _
    exact ((G k x).toLinearMap u i).map_zero
  add_mem' := by
    intro v w hv hw k i u x hx
    rw [MultilinearMap.map_update_add, hv k i u x hx, hw k i u x hx, add_zero]
  smul_mem' := by
    intro c v hv k i u x hx
    rw [MultilinearMap.map_update_smul, hv k i u x hx, smul_zero]

private lemma path (ha : Circle a) (hb : Circle b)
    (ht : ∀ t, Turns (a t) (b t) (planar ρ σ t)) : TurnPath ρ σ a b :=
  ⟨ha.zero,hb.zero,fun t => ⟨ha.unitary t,hb.unitary t⟩,
    fun i j => ⟨ha.diff i j,hb.diff i j⟩,ht⟩

private lemma gen (l : TurnLaws o G T S n) (ne : ρ ≠ σ)
    (p : TurnPath ρ σ a b) (w : V) :
    turnGenerator o ρ σ w - S ρ σ w ∈ nullSpace G := by
  intro k i u x hx
  rw [MultilinearMap.map_update_sub, sub_eq_zero]
  exact (generatorOfRot V o ρ σ ne w a b p ((G k x).toLinearMap u i)).unique
    (l.generator ρ σ ne a b p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 w k i u x hx)

private lemma stable (o : Ops V) (ne : ρ ≠ σ) (p : TurnPath ρ σ a b)
    (W : Submodule ℂ V) (hW : ∀ g, ∀ w ∈ W, o.rot g w ∈ W) (w : V) (hw : w ∈ W) :
    turnGenerator o ρ σ w ∈ W := by
  by_contra h
  obtain ⟨r,hr,hrW⟩ := Submodule.exists_le_ker_of_notMem h
  have d := generatorOfRot V o ρ σ ne w a b p r
  have eq (t : ℝ) : r (o.rot (a t,b t) w) = 0 := hrW (hW _ w hw)
  simp only [eq] at d
  exact hr (d.unique (hasDerivAt_const 0 0))

private lemma atTime (o : Ops V) (ne : ρ ≠ σ) (ha : Circle a) (hb : Circle b)
    (ht : ∀ t, Turns (a t) (b t) (planar ρ σ t)) (r : V →ₗ[ℂ] ℂ) (w : V) (t : ℝ) :
    HasDerivAt (fun s => r (o.rot (a s,b s) w))
      (r (o.rot (a t,b t) (turnGenerator o ρ σ w))) t := by
  have h := generatorOfRot V o ρ σ ne w a b (path ha hb ht) (r.comp (o.rot (a t,b t)))
  have d := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h :
    HasDerivAt (fun s => (r.comp (o.rot (a t,b t))) (o.rot (a s,b s) w))
      ((r.comp (o.rot (a t,b t))) (turnGenerator o ρ σ w)) (t-t))
  simp only [LinearMap.comp_apply, ← rotMul, ← ha.add, ← hb.add, show ∀ x : ℝ, t + (x - t) = x from fun x => by ring] at d
  exact d

private lemma fixed (o : Ops V) (ha : Circle a) (hb : Circle b) (v : V) :
    o.rot (a 0, b 0) v = v := by
  rw [ha.zero, hb.zero]
  change o.rot 1 v = v
  rw [map_one]
  rfl

private lemma null (l : TurnLaws o G T S n) (spin : SpinLaws o G S)
    (ne : ρ ≠ σ) (ha : Circle a) (hb : Circle b)
    (ht : ∀ t, Turns (a t) (b t) (planar ρ σ t)) (t : ℝ) (v : V) (hv : IsNull G v) :
    IsNull G (o.rot (a t,b t) v) := by
  obtain ⟨W,fin,mem,inv⟩ := o.finite v
  let U := W ⊓ nullSpace G
  letI : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le (show U ≤ W from inf_le_left)
  have hu (w : V) (hw : w ∈ U) : turnGenerator o ρ σ w ∈ U := by
    refine ⟨stable o ne (path ha hb ht) W inv w hw.1, ?_⟩
    have h := (nullSpace G).add_mem (gen l ne (path ha hb ht) w)
      (show S ρ σ w ∈ nullSpace G from spin.null ρ σ w hw.2)
    rwa [sub_add_cancel] at h
  intro k i u x hx
  let r := (G k x).toLinearMap u i
  refine unique U _ hu (fun s => r.comp (o.rot (a s,b s))) ?_
    (fun s w _ => atTime o ne ha hb ht r w s) t v ⟨mem,hv⟩
  intro w hw
  rw [LinearMap.comp_apply, fixed o ha hb]
  exact (show IsNull G w from hw.2) k i u x hx

private lemma adjGen (q : QuarterAngles o G) (l : TurnLaws o G T S n)
    (spin : SpinLaws o G S) (ne : ρ ≠ σ) (p : TurnPath ρ σ a b) (w : V) :
    o.star (turnGenerator o ρ σ w) -
      (sign ρ σ : ℂ) • turnGenerator o ρ σ (o.star w) ∈ nullSpace G := by
  have h : o.star (turnGenerator o ρ σ w - S ρ σ w) ∈ nullSpace G :=
    q.null_star _ (gen l ne p w)
  rw [map_sub] at h
  have k := (nullSpace G).add_mem h
    (show o.star (S ρ σ w) - (sign ρ σ : ℂ) • S ρ σ (o.star w) ∈ nullSpace G
      from spin.star ρ σ w)
  rw [sub_add_sub_cancel] at k
  have m := (nullSpace G).smul_mem (sign ρ σ : ℂ) (gen l ne p (o.star w))
  rw [smul_sub] at m
  have d := (nullSpace G).sub_mem k m
  rwa [sub_sub_sub_cancel_right] at d

private def adjTest (o : Ops V) (r : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ where
  toFun w := conj (r (o.star w))
  map_add' := by intros; simp
  map_smul' := by intros; simp [map_smulₛₗ]

private lemma intertwine (q : QuarterAngles o G) (l : TurnLaws o G T S n)
    (spin : SpinLaws o G S) (ne : ρ ≠ σ) (ha : Circle a) (hb : Circle b)
    (ht : ∀ t, Turns (a t) (b t) (planar ρ σ t))
    {c d : ℝ → SL2} (hc : Circle c) (hd : Circle d)
    (hu : ∀ t, Turns (c t) (d t) (planar ρ σ t))
    (t : ℝ) (v : V) :
    IsNull G (o.star (o.rot (a t,b t) v) -
      o.rot (c (sign ρ σ * t),d (sign ρ σ * t)) (o.star v)) := by
  obtain ⟨W,fin,mem,inv⟩ := o.finite v
  intro k i u x hx
  let r := (G k x).toLinearMap u i
  let e := sign ρ σ
  let R (s : ℝ) := r.comp (o.rot (c s,d s))
  let F (s : ℝ) := (adjTest o r).comp (o.rot (a s,b s)) - adjTest o (R (e*s))
  have zero (w : V) (_ : w ∈ W) : F 0 w = 0 := by
    simp [F, R, adjTest, fixed o ha hb, fixed o hc hd]
  have diff (s : ℝ) (w : V) (_ : w ∈ W) :
      HasDerivAt (fun z => F z w) (F s (turnGenerator o ρ σ w)) s := by
    have h : R (e*s) (o.star (turnGenerator o ρ σ w)) =
        e • R (e*s) (turnGenerator o ρ σ (o.star w)) := by
      have m := null l spin ne hc hd hu (e*s) _ (adjGen q l spin ne (path ha hb ht) w)
      have m' : R (e*s) (o.star (turnGenerator o ρ σ w) -
          (e : ℂ) • turnGenerator o ρ σ (o.star w)) = 0 := m k i u x hx
      rwa [map_sub, map_smul, sub_eq_zero, smul_eq_mul, ← Complex.real_smul] at m'
    have ds : HasDerivAt (fun z => e*z) e s := by
      simpa using (hasDerivAt_id' s).const_mul e
    have dr : HasDerivAt (fun z => R (e*z) (o.star w))
        (R (e*s) (o.star (turnGenerator o ρ σ w))) s := by
      rw [h]
      exact (atTime o ne hc hd hu r (o.star w) (e*s)).scomp s ds
    exact (atTime o ne ha hb ht (adjTest o r) w s).fun_sub dr.star
  have H := unique W _ (stable o ne (path ha hb ht) W inv) F zero diff t v mem
  change conj (r (o.star (o.rot (a t,b t) v))) - conj (r (o.rot (c (e*t),d (e*t)) (o.star v))) = 0 at H
  rw [← map_sub, ← map_sub] at H
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp H

private lemma good (q : QuarterAngles o G) (l : TurnLaws o G T S n)
    (spin : SpinLaws o G S) (ne : ρ ≠ σ) (ha : Circle a) (hb : Circle b)
    (ht : ∀ t, Turns (a t) (b t) (planar ρ σ t)) (t : ℝ) : Good o G (a t) (b t) := by
  refine ⟨null l spin ne ha hb ht t, ?_⟩
  intro A B hA hB v
  rw [show A = bar (b t) from Subtype.ext hA, show B = bar (a t) from Subtype.ext hB]
  have h := intertwine q l spin ne ha hb ht (refCircle hb) (refCircle ha)
    (refTurns ha hb ht) t v
  have e : sign ρ σ * (sign ρ σ * t) = t := by
    rcases sign_cases ρ σ with h|h <;> simp [h]
  simpa only [reflected,e] using h

end Plane

theorem planeNode : PlaneNode := by
  intro V _ _ o G T S n q l spin ρ σ a b ne ha hb ht t
  have turn (s : ℝ) : Turns (a (s/2)) (b (s/2)) (planar ρ σ s) := by
    simpa only [show (2:ℝ) * (s/2) = s by ring]
      using ht (s/2)
  simpa only [show 2*t/2 = t by ring] using
    Plane.good q l spin ne ha.half hb.half turn (2*t)

end
end TargetReconstruction.LabelTurns
