import TargetReconstruction.Bounds.Nodes
import TargetReconstruction.TargetCutoffs.Algebra
import TargetReconstruction.TargetCutoffs.Wrapped

/-! # Multilinearity and continuity of raw arrays at a fixed cutoff -/

namespace TargetReconstruction.Bounds
open Paper
noncomputable section

section
variable {R A : Type} [AddCommGroup R] [Module ℂ R] [Ring A] [Algebra ℂ A]
variable {L : ℕ+} (d : ℝ) (a b : Lattice L → R →ₗ[ℂ] A)

/-- Smearing is a finite sum of linear maps on the labels. -/
private def smear (f : Test) : R →ₗ[ℂ] A :=
  ∑ x, ((d / L : ℝ) : ℂ)^4 •
    (wrapped d true f (position (d / L) x) • a x +
     wrapped d false f (position (d / L) x) • b x)

private lemma smear_apply (f : Test) (r : R) :
    smear d a b f r = ∑ x, ((d / L : ℝ) : ℂ)^4 •
      (wrapped d true f (position (d / L) x) • a x r +
       wrapped d false f (position (d / L) x) • b x r) := by
  simp only [smear, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply]

/-- After a linear functional is applied, smearing is continuous in the test. -/
private def smearTest (hd : 0 < d) (D : A →ₗ[ℂ] ℂ) (r : R) : Test →L[ℂ] ℂ where
  toFun f := D (smear d a b f r)
  map_add' f g := by
    simp only [smear_apply, map_sum, map_smul, map_add, smul_eq_mul,
      (wrappedLinear d true _ hd).1, (wrappedLinear d false _ hd).1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_mul, add_mul, add_add_add_comm, mul_add]
  map_smul' z f := by
    simp only [RingHom.id_apply, smear_apply, map_sum, map_smul, map_add, smul_eq_mul,
      (wrappedLinear d true _ hd).2, (wrappedLinear d false _ hd).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc z, mul_assoc z, ← mul_add, mul_left_comm]
  cont := by
    simp only [smear_apply, map_sum, map_smul, map_add, smul_eq_mul]
    apply continuous_finsetSum
    intro x _
    exact continuous_const.mul
      (((wrappedContinuous d true _ hd).mul continuous_const).add
       ((wrappedContinuous d false _ hd).mul continuous_const))

variable {k : ℕ} (E : A →ₗ[ℂ] ℂ)

/-- The other factors stay in their original order when one slot varies. -/
private lemma vary (v : Fin k → R) (g : Fin k → Test) (j : Fin k) :
    ∃ D : A →ₗ[ℂ] ℂ, ∀ r f,
      E (List.ofFn fun i => smear d a b (Function.update g j f i)
        (Function.update v j r i)).prod = D (smear d a b f r) := by
  let t := fun i => smear d a b (g i) (v i)
  refine ⟨E.comp ((MultilinearMap.mkPiAlgebraFin ℂ k A).toLinearMap t j), fun r f => ?_⟩
  rw [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  apply congrArg (fun h : Fin k → A => E (List.ofFn h).prod)
  funext i
  by_cases e : i = j
  · subst i
    simp only [Function.update_self]
  · simp only [Function.update_of_ne e, t]

private lemma arrayMulti (hd : 0 < d) (T : Word R → ℂ)
    (hT : ∀ (v : Fin k → R) g, T (word v g) =
      E (List.ofFn fun i => smear d a b (g i) (v i)).prod)
    (K : Fin k → Set Space) : Multi T K := by
  have slot (v : Fin k → R) (g : Fin k → Test) (j : Fin k) :
      ∃ D : A →ₗ[ℂ] ℂ, ∀ r f, T (word (Function.update v j r) (Function.update g j f)) =
        D (smear d a b f r) := by
    simp only [hT]
    exact vary d a b E v g j
  have testSlot (v : Fin k → R) (g : Fin k → Test) (j : Fin k) :
      ∃ F : Test →L[ℂ] ℂ, ∀ f, T (word v (Function.update g j f)) = F f := by
    obtain ⟨D, hD⟩ := slot v g j
    refine ⟨smearTest d a b hd D (v j), fun f => ?_⟩
    have h := hD (v j) f
    rw [Function.update_eq_self] at h
    exact h
  constructor
  · intro v g _ j z x y
    obtain ⟨D, hD⟩ := slot v g j
    have h (r : R) := hD r (g j)
    simp only [Function.update_eq_self] at h
    rw [h, h, h, map_add, map_smul, map_add, map_smul, smul_eq_mul]
  · intro v g _ j z f f' _ _
    obtain ⟨F, hF⟩ := testSlot v g j
    rw [hF, hF, hF, map_add, map_smul, smul_eq_mul]
  · intro v g _ j
    obtain ⟨F, hF⟩ := testSlot v g j
    simp only [hF]
    exact F.continuous.comp continuous_subtype_val

end

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (X : RawArray p N Z) (m n : ℕ)

private def site (x : Lattice (N m n)) : X.R →ₗ[ℂ] Observables (N m n) where
  toFun r := ⟨X.Φ m n r x, X.tame m n r x⟩
  map_add' r s := Subtype.ext (congrFun (map_add (X.Φ m n) r s) x)
  map_smul' z r := Subtype.ext (congrFun (map_smul (X.Φ m n) z r) x)

/-- On fields the central turn acts by the linear Grassmann parity map. -/
private def turnedSite (x : Lattice (N m n)) : X.R →ₗ[ℂ] Observables (N m n) where
  toFun r := site X m n x (X.turn (-1,-1) • r)
  map_add' r s := by rw [smul_add, map_add]
  map_smul' z r := by
    apply Subtype.ext
    funext U
    change X.Φ m n (X.turn (-1,-1) • (z • r)) x U =
      z • X.Φ m n (X.turn (-1,-1) • r) x U
    rw [X.parity, X.parity, map_smul, Pi.smul_apply, Pi.smul_apply, map_smul]

private lemma smearValue (f : Test) (r : X.R) (U : GaugeField (N m n * 2)) :
    (smear (p m) (site X m n) (turnedSite X m n) f r).val U =
      ∑ x : Lattice (N m n), ((p m / N m n : ℝ) : ℂ)^4 •
        (wrapped (p m) true f (position (p m / N m n) x) • X.Φ m n r x U +
         wrapped (p m) false f (position (p m / N m n) x) •
           X.Φ m n (X.turn (-1,-1) • r) x U) := by
  rw [smear_apply]
  change (Observables (N m n)).val _ U = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem arrayNode : ArrayNode := by
  intro c p N β Z X hc hp m n k K
  obtain ⟨E, hE, -⟩ := linearExpectation (N m n) (β m n) c hc
  refine arrayMulti (p m) (site X m n) (turnedSite X m n) E (hp m) _ ?_ K
  intro v g
  rw [hE, RawArray.value]
  apply congrArg (expectation (β m n) c)
  funext U
  let eval := (Pi.evalMonoidHom (fun _ : GaugeField (N m n * 2) => Grassmann (N m n)) U).comp
    (Observables (N m n)).val.toMonoidHom
  change _ = eval _
  rw [map_list_prod, word, List.map_ofFn, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact (smearValue X m n (g i) (v i) U).symm

end
end TargetReconstruction.Bounds
