import OrderedLinks.Flow

/-! A smooth representative on the parameter space gives actual successive derivatives of the physical function. At each step the inner derivatives exist along a neighborhood of the next path. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : ℕ} {t : ℝ} {V : Config m}
    {h : Fin n → Link m → Fin 3 → ℝ}

theorem step_deriv {f : E → F} (v : Fin (n+1) → E) (x : E)
    (c : ContDiff ℝ (n+1 : ℕ) f) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n f (x+s • v 0) (Fin.tail v))
      (iteratedFDeriv ℝ (n+1) f x v) 0 := by
  have d : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    c.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n) x
  have u : HasDerivAt (fun s : ℝ => x + s • v 0) (v 0) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (v 0)).const_add x)
  rw [d.iteratedFDeriv_succ_apply_left']
  exact (d.continuousMultilinear_apply_const (Fin.tail v)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 u (by simp)

theorem chain {f : E → F} {g : Config m → F} {x : E} (v : Fin n → E)
    (c : ContDiff ℝ n f)
    (e : ∀ᶠ y : Fin n → ℝ in 𝓝 0,
      g (flow t h y V) = f (x + ∑ i, y i • v i)) :
    regular t g h V ∧ successive t g h V = iteratedFDeriv ℝ n f x v := by
  induction n generalizing V x with
  | zero =>
    have b := e.self_of_nhds
    simpa [regular,successive,flow,iteratedFDeriv_zero_apply] using b
  | succ n ih =>
    have a : ∀ᶠ s in 𝓝 (0:ℝ), regular t g (Fin.tail h) (turn t (h 0) s V) ∧
        successive t g (Fin.tail h) (turn t (h 0) s V) =
          iteratedFDeriv ℝ n f (x+s • v 0) (Fin.tail v) := by
      filter_upwards [slices e] with s hs
      refine ih (Fin.tail v) (c.of_le (by simp)) ?_
      filter_upwards [hs] with y hy
      rw [split,Fin.sum_univ_succ,Fin.cons_zero,← add_assoc] at hy
      simpa only [Fin.cons_succ,Fin.tail] using hy
    have b := (step_deriv v x c).congr_of_eventuallyEq
      (f₁ := fun s => successive t g (Fin.tail h) (turn t (h 0) s V)) (a.mono fun _ q => q.2)
    rw [regular,successive]
    exact ⟨⟨b.differentiableAt,a.mono fun _ q => q.1⟩,b.deriv⟩

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.step_deriv
#print axioms XuGap.OrderedLinks.chain
