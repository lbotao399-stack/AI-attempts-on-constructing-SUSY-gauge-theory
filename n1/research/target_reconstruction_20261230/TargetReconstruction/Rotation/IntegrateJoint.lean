import TargetReconstruction.Rotation.Nodes

/-! # Differentiating a correlation with independent label parameters -/

namespace TargetReconstruction.Rotation.Integration
open Matrix Paper Complex
open scoped ComplexConjugate ContDiff Topology
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {a b : ℝ → SL2} {k : ℕ}

private lemma evalDiff {ι : Type} (p : MvPolynomial ι ℂ) (g : ℝ → ι → ℂ)
    (dg : ∀ i, DifferentiableAt ℝ (fun t => g t i) 0) :
    DifferentiableAt ℝ (fun t => p.eval (g t)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using! hp.mul (dg i)

private lemma expand (o : Ops V) (v : V)
    (da : ∀ i j, DifferentiableAt ℝ (fun t => (a t).val i j) 0)
    (db : ∀ i j, DifferentiableAt ℝ (fun t => (b t).val i j) 0) :
    ∃ (n : ℕ) (e : Fin n → V) (c : Fin n → ℝ → ℂ),
      (∀ j, DifferentiableAt ℝ (c j) 0) ∧
      ∀ t, o.rot (a t, b t) v = ∑ j, c j t • e j := by
  obtain ⟨W, fin, hv, hw⟩ := o.finite v
  letI := fin
  let E := Module.finBasis ℂ W
  choose r hr using fun i => (E.coord i).exists_extend
  refine ⟨_, fun i => (E i : V), fun i t => r i (o.rot (a t, b t) v), ?_, ?_⟩
  · intro i
    obtain ⟨p, hp⟩ := o.polynomial v (r i)
    simp only [hp]
    apply evalDiff
    rintro ⟨u,j,l⟩
    cases u
    · exact db j l
    · exact da j l
  · intro t
    let w : W := ⟨_, hw (a t, b t) v hv⟩
    have e (i) : r i (o.rot (a t, b t) v) = E.repr w i :=
      DFunLike.congr_fun (hr i) w
    simp only [e]
    exact (congrArg W.subtype (E.sum_repr w) |>.trans rfl).symm.trans (by
      rw [map_sum]; simp)

private lemma prodDiff {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (h : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun t => ∏ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

abbrev Params (k : ℕ) := (Fin k → Space) × (Fin k → ℝ)

def joint (o : Ops V) (G : Points V) (a b : ℝ → SL2) (u : Fin k → V) (p : Params k) :=
  G k p.1 (fun i => o.rot (a (p.2 i), b (p.2 i)) (u i))

lemma jointDiff (h : RightAngles o G) (u : Fin k → V) {x : Fin k → Space}
    (hx : Function.Injective x)
    (da : ∀ i j, DifferentiableAt ℝ (fun t => (a t).val i j) 0)
    (db : ∀ i j, DifferentiableAt ℝ (fun t => (b t).val i j) 0) :
    DifferentiableAt ℝ (joint o G a b u) (x, 0) := by
  have nh : {y : Fin k → Space | Function.Injective y} ∈ 𝓝 x := by
    change ∀ᶠ y in 𝓝 x, ∀ ⦃i j⦄, y i = y j → i = j
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Filter.Eventually.of_forall fun _ _ => e
    have ne : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne e)
    exact (((continuous_apply i).sub (continuous_apply j)).continuousAt.eventually_ne ne).mono
      fun _ hne he => False.elim (hne (sub_eq_zero.mpr he))
  choose n e c dc hc using fun i => expand o (u i) da db
  have eq (p : Params k) : joint o G a b u p =
      ∑ r : (i : Fin k) → Fin (n i), (∏ i, c i (r i) (p.2 i)) *
        G k p.1 (fun i => e i (r i)) := by
    simp only [joint, hc, MultilinearMap.map_sum, MultilinearMap.map_smul_univ, smul_eq_mul]
  rw [funext eq]
  apply DifferentiableAt.fun_sum
  intro r _
  apply DifferentiableAt.mul
  · apply prodDiff Finset.univ (fun i (p : Params k) => c i (r i) (p.2 i))
    intro i
    exact (dc i (r i)).comp (x, (0 : Fin k → ℝ))
      (show DifferentiableAt ℝ (fun p : Params k => p.2 i) (x,0) by fun_prop)
  · have d : DifferentiableAt ℝ (fun p : Params k => p.1) (x,0) := by fun_prop
    have g : DifferentiableAt ℝ (fun q => G k q (fun i => e i (r i))) (x, (0 : Fin k → ℝ)).1 :=
      ((h.smooth k _).differentiableOn (by simp)).differentiableAt nh
    exact g.comp (x, (0 : Fin k → ℝ)) d

end
end TargetReconstruction.Rotation.Integration

