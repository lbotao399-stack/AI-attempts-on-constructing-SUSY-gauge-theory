import TargetReconstruction.TargetCutoffs.Smeared

/-! # Words supported inside the box give the lattice correlations. -/

namespace TargetReconstruction
open Matrix Complex Paper
noncomputable section

private lemma expandOrdered {X A : Type} [Fintype X] [Ring A] [Algebra ℂ A] {k : ℕ}
    (w : Fin k → X → ℂ) (a : Fin k → X → A) :
    (List.ofFn fun i => ∑ x, w i x • a i x).prod =
      ∑ x : Fin k → X, (∏ i, w i (x i)) • (List.ofFn fun i => a i (x i)).prod := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => w i.succ) (fun i => a i.succ),
      ← (Fin.consEquiv (fun _ : Fin (k+1) => X)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {N : ℕ+}

private def boxSite (F : SiteFields o N) (v : V) (x : Lattice N) : Observables N :=
  ⟨F.φ v x, F.tame v x⟩

private lemma boxSum (h10 : WrappedBox) (F : SiteFields o N) {d : ℝ} (hd : 0 < d) (v : V) (f : Test)
    (hf : ∀ y ∈ tsupport f, ∀ μ, |y μ| < d / 2) :
    F.observable d v f = ∑ x, ((((d / N : ℝ) : ℂ)^4) * f (position (d / N) x)) • boxSite F v x := by
  apply Subtype.ext
  change F.smeared d v f = (Observables N).val _
  rw [map_sum]
  funext U
  rw [SiteFields.smeared, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨ht, hf'⟩ := h10 N d x f hd hf
  rw [ht, hf', zero_smul, add_zero, ← mul_smul]
  rfl

/-- Expanding the ordered product over sites gives the correlation in the target. -/
theorem boxWords_of (h3 : LinearExpectation) (h10 : WrappedBox) : BoxWords := by
  intro V _ _ o j d β c N F Z hd hc hF k l f hf
  obtain ⟨E, hE, -⟩ := h3 N β c hc
  let v := fun i => j (Pi.single (l i) 1)
  let a : ℝ := d / N
  rw [F.value_eq d β c E hE, List.map_ofFn, latticeCorrelation]
  change E (List.ofFn fun i => F.observable d (v i) (f i)).prod = _
  simp_rw [fun i => boxSum h10 F hd (v i) (f i) (hf i)]
  rw [expandOrdered (fun i x => (a : ℂ)^4 * f i (position a x)) (fun i => boxSite F (v i)), map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hE]
  congr 1
  apply congrArg (expectation β c)
  funext U
  let ev := (Pi.evalAlgHom ℂ (fun _ : GaugeField (N*2) => Grassmann N) U).comp (Observables N).val
  change ev (List.ofFn fun i => boxSite F (v i) (x i)).prod = _
  rw [map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => hF (l i) (x i) U))

end
end TargetReconstruction
