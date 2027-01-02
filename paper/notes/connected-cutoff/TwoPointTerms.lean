import TwoPointJet

/-! # Finite diagonal derivative expansion of a two-point contact term

The ordered normal derivatives act on the test in its first argument,
holding the second fixed. Coefficients are tempered distributions on
the diagonal. Translation invariance passes to every coefficient.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 18000
namespace Paper.Occupied.TwoPoint
open LineDeriv
open scoped SchwartzMap
noncomputable section

def normalJet (j : ℕ) (p : Fin j → Fin 4) : 𝓢(Sites,ℂ) →L[ℂ] 𝓢(Space,ℂ) :=
  trace ∘L iteratedLineDerivOpCLM ℂ 𝓢(Sites,ℂ) (normal ∘ p)

theorem normalJet_apply (j : ℕ) (p : Fin j → Fin 4) (f : 𝓢(Sites,ℂ)) (z : Space) :
    normalJet j p f z = iteratedFDeriv ℝ j f (fun _ => z) (fun i => normal (p i)) :=
  SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv

private theorem normalJet_succ (n : ℕ) (p : Fin (n+1) → Fin 4) (f : 𝓢(Sites,ℂ)) :
    normalJet (n+1) p f =
      normalJet n (Fin.init p) (∂_{normal (p (Fin.last n))} f) := by
  simp only [normalJet,ContinuousLinearMap.comp_apply,iteratedLineDerivOpCLM_apply]
  rw [iteratedLineDerivOp_succ_right]
  rfl

def monomial : ∀ j : ℕ, (Fin j → Fin 4) → 𝓢(Space,ℂ) →L[ℂ] 𝓢(Sites,ℂ)
  | 0, _ => lift
  | n+1, p => ((n:ℝ)+1)⁻¹ • (times (p (Fin.last n)) ∘L monomial n (Fin.init p))

theorem monomial_apply (j : ℕ) (p : Fin j → Fin 4) (g : 𝓢(Space,ℂ)) (x : Sites) :
    monomial j p g x =
      ((j.factorial:ℝ)⁻¹ * (∏ i, coord (p i) x) * cutoff (diff x)) • g (base x) := by
  induction j with
  | zero => simp [monomial,lift_apply]
  | succ n ih =>
    rw [monomial,smul_apply,ContinuousLinearMap.comp_apply,value_smul,times_apply,
      ih,smul_smul,smul_smul,Fin.prod_univ_castSucc,Nat.factorial_succ]
    congr 1
    rw [Nat.cast_mul,Nat.cast_succ,mul_inv_rev]
    simp only [Fin.init_def]
    ring

theorem monomial_translate (j : ℕ) (p : Fin j → Fin 4) (v : Space) (g : 𝓢(Space,ℂ)) :
    monomial j p (orbitTranslate v g) = orbitTranslate (diag v) (monomial j p g) := by
  induction j with
  | zero => exact lift_translate g v
  | succ n ih =>
    simp only [monomial,smul_apply,ContinuousLinearMap.comp_apply,ih,times_translate,real_map]

theorem expansion (j : ℕ) (f : 𝓢(Sites,ℂ)) :
    term j f = ∑ p : Fin j → Fin 4, monomial j p (normalJet j p f) := by
  induction j generalizing f with
  | zero =>
    rw [Fintype.sum_unique]
    rfl
  | succ n ih =>
    rw [term_succ]
    simp_rw [ih,map_sum]
    rw [Finset.smul_sum]
    simp_rw [Finset.smul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 4)) _ _ ?_
    intro q
    rw [normalJet_succ,monomial,smul_apply,ContinuousLinearMap.comp_apply]
    have h : Fin.init (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 4) q) = q.2 := by
      funext i
      simp [Fin.init_def]
    simp only [h,Fin.snocEquiv_apply,Fin.snoc_last]

/-- Coefficient of a derivative acting directly on the test. -/
def coefficient (T U : 𝓢(Sites,ℂ) →L[ℂ] ℂ) (j : ℕ) (p : Fin j → Fin 4) :
    𝓢(Space,ℂ) →L[ℂ] ℂ := (T-U) ∘L monomial j p

theorem coefficient_permutation (T U : 𝓢(Sites,ℂ) →L[ℂ] ℂ)
    (j : ℕ) (p : Fin j → Fin 4) (e : Equiv.Perm (Fin j)) :
    coefficient T U j (p ∘ e) = coefficient T U j p := by
  have h : monomial j (p ∘ e) = monomial j p := by
    ext g x
    simp only [monomial_apply,Function.comp_apply,
      Equiv.prod_comp e (fun i => coord (p i) x)]
  rw [coefficient,coefficient,h]

theorem coefficient_invariant (T U : 𝓢(Sites,ℂ) →L[ℂ] ℂ)
    (ht : ∀ (v : Space) f, T (orbitTranslate (fun _ => v) f) = T f)
    (hu : ∀ (v : Space) f, U (orbitTranslate (fun _ => v) f) = U f)
    (j : ℕ) (p : Fin j → Fin 4) (v : Space) (g : 𝓢(Space,ℂ)) :
    coefficient T U j p (orbitTranslate v g) = coefficient T U j p g := by
  change T (monomial j p (orbitTranslate v g)) - U (monomial j p (orbitTranslate v g)) =
    T (monomial j p g) - U (monomial j p g)
  rw [monomial_translate,show diag v = (fun _ => v : Sites) from rfl,ht,hu]

/-- The contact ambiguity of any two extensions of common order at most m.
The test may have arbitrary Schwartz support, including the diagonal. -/
theorem contact_terms {w m : ℕ}
    (T U : 𝓢(Sites,ℂ) →L[ℂ] ℂ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hT : ∀ f, ‖T f‖ ≤ C * jetSize w m f) (hU : ∀ f, ‖U f‖ ≤ D * jetSize w m f)
    (he : ∀ f : 𝓢(Sites,ℂ), HasCompactSupport f →
      (∀ x ∈ tsupport f, Function.Injective x) → T f = U f)
    (f : 𝓢(Sites,ℂ)) :
    T f - U f = ∑ j ∈ Finset.range (m+1), ∑ p : Fin j → Fin 4,
      coefficient T U j p (normalJet j p f) := by
  have h := lattice_collision_unique (k:=2) T U hC hD hT hU he (f-poly m f) (remainder m f)
  rw [map_sub,map_sub] at h
  calc
    _ = (T-U) (poly m f) := by
      change _ = T (poly m f) - U (poly m f)
      linear_combination h
    _ = _ := by
      unfold poly
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [expansion,map_sum]
      rfl

end
end Paper.Occupied.TwoPoint
