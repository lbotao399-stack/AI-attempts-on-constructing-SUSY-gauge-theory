import TargetReconstruction.VacuumSectors.Nodes
import TargetReconstruction.Reconstruction.Cyclic
import GoT.Lib.Lorentz

namespace TargetReconstruction.Donor.Back
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : TargetReconstruction.Ops V}
  {T : TargetReconstruction.Theory V}

/-- The identity Lorentz matrix acts trivially on the target coordinates. -/
theorem lor_one (x : Space) : WithLp.toLp 2 (Paper.lorentz 1 *ᵥ x.ofLp) = x :=
  toOld.injective ((toOld_lorentz 1 x).trans (GoT.Lorentz.lorentz_one _))

/-- The group law splits off the translation. -/
private theorem split_action (h : Wightman o T) (a : Space) (A : GoT.SL2) :
    T.poincare a A = (T.poincare 0 A).trans (T.poincare a 1) := by
  simpa only [lor_one, add_zero, one_mul] using h.poincare_mul a 0 1 A

/-- Restriction to the two subgroups gives the donor representation. -/
private def rep (h : Wightman o T) : PoincareRep T.H where
  trans x := T.poincare (toOld.symm x) 1
  trans_add x y v := by
    have e := h.poincare_mul (toOld.symm x) (toOld.symm y) 1 1
    rw [lor_one, one_mul] at e
    rw [map_add, e]
    rfl
  trans_continuous v := (h.poincare_continuous v).comp
    (toOld.symm.continuous.prodMk (continuous_const (y := (1 : GoT.SL2))))
  lor := {
    toFun := T.poincare 0
    map_one' := h.poincare_one
    map_mul' := fun A B => by
      have e := h.poincare_mul 0 0 A B
      rw [show WithLp.toLp 2 (Paper.lorentz A *ᵥ (0 : Space).ofLp) = 0 from
        toOld.injective (by rw [toOld_lorentz, map_zero, map_zero]), add_zero] at e
      exact e }
  lor_continuous v := (h.poincare_continuous v).comp
    ((continuous_const (y := (0 : Space))).prodMk continuous_id)
  covariant A x v := by
    obtain ⟨y, rfl⟩ := toOld.surjective x
    have e := h.poincare_mul 0 y A 1
    rw [zero_add, mul_one, split_action h _ A] at e
    change T.poincare 0 A (T.poincare (toOld.symm (toOld y)) 1 v) =
      T.poincare (toOld.symm (GoT.lorentz A (toOld y))) 1 (T.poincare 0 A v)
    rw [← toOld_lorentz, toOld.symm_apply_apply, toOld.symm_apply_apply]
    exact DFunLike.congr_fun e.symm v

/-- The representation recovers both the action and its smooth domain. -/
private theorem action_data (h : Wightman o T) (r : Regular T) :
    ∃ U : PoincareRep T.H, T.domain = U.smooth ∧
      T.poincare = fun a A => (U.lor A).trans (U.trans (toOld a)) := by
  refine ⟨rep h, ?_, ?_⟩
  · ext ψ
    rw [r.smooth]
    change _ ↔ ContDiff ℝ ∞ fun x => T.poincare (toOld.symm x) 1 ψ
    constructor
    · exact fun c => c.comp toOld.symm.toContinuousLinearEquiv.contDiff
    · intro c
      simpa [Function.comp_def] using c.comp toOld.toContinuousLinearEquiv.contDiff
  · funext a A
    change _ = (T.poincare 0 A).trans (T.poincare (toOld.symm (toOld a)) 1)
    rw [toOld.symm_apply_apply, ← split_action h]

/-- The combined linearity identity gives a linear map. -/
private def linearize {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (f : X → Y) (h : ∀ (z : ℂ) x y, f (z • x + y) = z • f x + f y) : X →ₗ[ℂ] Y where
  toFun := f
  map_add' x y := by simpa using h 1 x y
  map_smul' z x := by
    have e : f 0 = 0 := by simpa using (h 1 0 0).symm
    simpa [e] using h z x 0

/-- Transporting the tests and bundling both linearities recovers the field. -/
private theorem field_data (h : Wightman o T) :
    ∃ φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ T.domain, T.field = fun v f => φ v (pull f) := by
  let F (v : V) := linearize (T.field v) (fun z f g => LinearMap.ext (h.linear v z f g))
  let Φ := linearize F (by
    intro z v w
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro ψ
    simp only [F, linearize, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact h.linear_label z v w f ψ)
  let M : GoT.Test →L[ℂ] TargetReconstruction.Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ toOld.toContinuousLinearEquiv
  refine ⟨(LinearMap.llcomp ℂ GoT.Test TargetReconstruction.Test (Module.End ℂ T.domain)
    |>.flip M.toLinearMap).comp Φ, ?_⟩
  funext v f
  change T.field v f = T.field v (unpull (pull f))
  congr 1
  ext x
  exact (pull_toOld f x).symm

/-- The inverse complex coordinate permutation restores the spatial signs. -/
def backC (x : Fin 4 → ℂ) : Fin 4 → ℂ := ![-x 1, -x 2, -x 3, x 0]

/-- The inverse complex permutation cancels the change of coordinates. -/
theorem back_toOld (x : Fin 4 → ℂ) : backC (toOldC x) = x := by
  funext μ
  fin_cases μ <;> simp [backC]

/-- The complex permutation cancels its inverse. -/
theorem toOld_back (x : Fin 4 → ℂ) : toOldC (backC x) = x := by
  funext μ
  fin_cases μ <;> simp [backC]

/-- Equality of the components identifies the theory after identifying the two domains. -/
private theorem assemble {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω₀ : H) (D : Submodule ℂ H) (F : V → TargetReconstruction.Test → Module.End ℂ D)
    (P : Space → GoT.SL2 → H ≃ₗᵢ[ℂ] H)
    (C : {k : ℕ} → (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ)
    (U : PoincareRep H) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ D)
    (d : D = U.smooth) (p : P = fun a A => (U.lor A).trans (U.trans (toOld a)))
    (f : F = fun v g => φ v (pull g)) (m : Ω₀ ∈ D) :
    ∃ (U : PoincareRep H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
      (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ),
      (⟨H, Ω₀, D, F, P, C⟩ : TargetReconstruction.Theory V) = new U Ω φ W := by
  subst d
  subst p
  subst f
  refine ⟨U, ⟨Ω₀, m⟩, φ, fun k v z => C v (fun j => backC (z j)), ?_⟩
  simp only [new, back_toOld]

/-- Every regular Wightman theory has the data of a transported donor theory. -/
theorem data (h : Wightman o T) (r : Regular T) :
    ∃ (U : PoincareRep T.H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
      (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ), T = new U Ω φ W := by
  obtain ⟨U, d, p⟩ := action_data h r
  obtain ⟨φ, f⟩ := field_data h
  have m := h.vacuum_mem
  clear r h
  rcases T with @⟨H, g, i, c, Ω₀, D, F, P, C⟩
  exact assemble Ω₀ D F P C U φ d p f m

end
end TargetReconstruction.Donor.Back
