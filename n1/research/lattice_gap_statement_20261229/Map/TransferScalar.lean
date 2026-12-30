import LatticeGap.Xi.Nodes
import XuGap.NativeWardScalar947

/-! U17: upstream's last step (linear algebra) applied to our node `AuxiliaryTransfer`. -/

noncomputable section
open scoped BigOperators Topology SchwartzMap InnerProductSpace
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap.Xi

namespace LatticeGap.U17

/-- Convergence to zero in the finite-dimensional space of labels, tested on linear functionals. -/
def Small {L : Type} [AddCommGroup L] [Module ℂ L] (V : ℕ → L) : Prop :=
  ∀ ℓ : L →ₗ[ℂ] ℂ, Tendsto (fun j => ℓ (V j)) atTop (𝓝 0)

/-- What the note proves before its last step. `m` is the mean value in P per unit volume. -/
structure ShellInput (T : Theory) (ω ν : Word T.L → ℂ) (ch : Module.End ℂ T.L) (d : ℝ) (ξ : ℂ) where
  /-- The constant of the pair in P. [MG Nonvanishing (6)] -/
  ξP : ℂ
  pair : ∀ f g : Test, SepP d [f, g] → ν [(T.φ, f), (T.φ, g)] = ξP * (∫ x, f x) * ∫ x, g x
  m : T.L →ₗ[ℂ] ℂ
  /-- The Ward identity of one field in P. [(5)] -/
  ward : ∀ Y ∈ T.dim 11, m (T.δb 0 Y) = 0
  /-- Finitely many rotations and powers of the charge, with weights: the average is neutral and
  scalar. Representation theory of a compact group. -/
  k : ℕ
  g : Fin k → SL2 × SL2
  c : Fin k → ℕ
  w : Fin k → ℂ
  w_sum : ∑ i, w i = 1
  neutral : ∀ V ∈ T.dim 12, ∀ h, T.rot h (∑ i, w i • T.rot (g i) ((ch ^ c i) V)) =
    ∑ i, w i • T.rot (g i) ((ch ^ c i) V)
  charge : ∀ V ∈ T.dim 12, ch (∑ i, w i • T.rot (g i) ((ch ^ c i) V)) =
    ∑ i, w i • T.rot (g i) ((ch ^ c i) V)
  /-- The coefficients of the short-distance expansion, for the profiles and the rotated profiles. -/
  D : ℕ → T.L
  D_dim : ∀ j, D j ∈ T.dim 12
  u : Fin k → ℕ → T.L
  u_dim : ∀ i j, u i j ∈ T.dim 12
  /-- Covariance in A. -/
  rotated : ∀ i, Small fun j => u i j - T.rot (g i) ((ch ^ c i) (D j))
  /-- The coefficients are closed up to the error. [(10)] -/
  closed : ∀ i, Small fun j => T.δb 0 (T.rot (g i) ((ch ^ c i) (D j)))
  /-- The expansion in P. [(8)] -/
  mean : ∀ i, Tendsto (fun j => ξP - ξ - m (u i j)) atTop (𝓝 0)

section
variable {L : Type} [AddCommGroup L] [Module ℂ L]

theorem small_coord {S : Submodule ℂ L} {n : ℕ} (e : S ≃ₗ[ℂ] (Fin n → ℂ)) {V : ℕ → S}
    (h : Small fun j => (V j : L)) : Tendsto (fun j => e (V j)) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend ((LinearMap.proj i).comp e.toLinearMap)
  refine (h ℓ).congr fun j => ?_
  exact LinearMap.congr_fun hℓ (V j)
end

/-- The conclusion of U17 from the inputs, by upstream's theorem. -/
theorem same {T : Theory} (hl : LabelClauses T) {ω ν : Word T.L → ℂ} {ch : Module.End ℂ T.L}
    (four : ChargeFour T ω ch) {d : ℝ} {ξ : ℂ} (H : ShellInput T ω ν ch d ξ) : H.ξP = ξ := by
  haveI := hl.spaces.dim_finite 12
  haveI := hl.spaces.dim_finite 13
  have pow : ∀ n, ∀ V ∈ T.dim 12, (ch ^ n) V ∈ T.dim 12 := by
    intro n
    induction n with
    | zero => exact fun V h => h
    | succ n ih => exact fun V h => by rw [pow_succ']; exact four.dim _ _ (ih V h)
  let e := (Module.finBasis ℂ (T.dim 12)).equivFun
  let e' := (Module.finBasis ℂ (T.dim 13)).equivFun
  let a : Fin H.k → T.dim 12 →ₗ[ℂ] T.dim 12 := fun i =>
    ((T.rot (H.g i)).comp (ch ^ H.c i)).restrict fun V h =>
      hl.rotations.rot_dim _ _ _ (pow _ V h)
  let q : T.dim 12 →ₗ[ℂ] T.dim 13 := (T.δb 0).restrict fun V h => (hl.charges.δ_dim 0 12 V h).2
  let b : T.dim 11 →ₗ[ℂ] T.dim 12 := (T.δb 0).restrict fun V h => (hl.charges.δ_dim 0 11 V h).2
  let N : Submodule ℂ (T.dim 12) :=
    { carrier := {V | (∀ h, T.rot h (V : T.L) = V) ∧ ch (V : T.L) = V}
      add_mem' := fun x y => ⟨fun h => by simp [x.1 h, y.1 h], by simp [x.2, y.2]⟩
      zero_mem' := by simp
      smul_mem' := fun c x hx => ⟨fun h => by simp [hx.1 h], by simp [hx.2]⟩ }
  refine XuGap.NativeWardScalar947.actual_rotated_scalar_equal (l := atTop)
    (fun i => e.toLinearMap ∘ₗ a i ∘ₗ e.symm.toLinearMap) H.w H.w_sum
    (N.comap e.symm.toLinearMap) (e.toLinearMap ∘ₗ b)
    (e'.toLinearMap ∘ₗ q ∘ₗ e.symm.toLinearMap)
    (H.m ∘ₗ (T.dim 12).subtype ∘ₗ e.symm.toLinearMap) ξ H.ξP
    (fun j => e ⟨H.D j, H.D_dim j⟩) (fun i j => e ⟨H.u i j, H.u_dim i j⟩) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x
    have := (e.symm x).2
    have key : ((e.symm (∑ i, H.w i • e (a i (e.symm x))) : T.dim 12) : T.L) =
        ∑ i, H.w i • T.rot (H.g i) ((ch ^ H.c i) (e.symm x : T.L)) := by
      simp [map_sum, a]
    show e.symm (∑ i, H.w i • e (a i (e.symm x))) ∈ N
    refine ⟨fun h => ?_, ?_⟩
    · rw [key]; exact H.neutral _ this h
    · rw [key]; exact H.charge _ this
  · intro x hx h0
    have h1 : q (e.symm x) = 0 := e'.map_eq_zero_iff.1 h0
    obtain ⟨Y, hY, h2⟩ := four.exact _ (e.symm x).2 hx.1 hx.2 (congrArg Subtype.val h1)
    refine ⟨⟨Y, hY⟩, ?_⟩
    have : b ⟨Y, hY⟩ = e.symm x := Subtype.ext h2.symm
    show e (b ⟨Y, hY⟩) = x
    rw [this, e.apply_symm_apply]
  · intro y
    show H.m ((e.symm (e (b y)) : T.dim 12) : T.L) = 0
    rw [e.symm_apply_apply]
    exact H.ward _ y.2
  · intro i
    have := small_coord e (V := fun j => ⟨H.u i j, H.u_dim i j⟩ - a i ⟨H.D j, H.D_dim j⟩) (H.rotated i)
    simpa using this
  · intro i
    have := small_coord e' (V := fun j => q (a i ⟨H.D j, H.D_dim j⟩)) (H.closed i)
    simpa using this
  · intro i
    simpa using H.mean i

/-- **U17 from the shell inputs.** -/
theorem auxiliaryTransfer
    (H : ∀ T : Theory, LabelClauses T → Operators T →
      ∀ (ω ν : Word T.L → ℂ) (ch : Module.End ℂ T.L) (d : ℝ) (r : ℕ → ℝ), 0 < d → (∀ j, 0 < r j) →
        Tendsto r atTop (𝓝 0) → EuclideanVacuum T ω ch → Rules T (SepP d) ν → Periodic T d ν →
        CommonExpansion T d ω ν r →
        ∀ ξ : ℂ, (∀ f g : Test, TimeOrdered ![f, g] →
          ω [(T.φ, f), (T.φ, g)] = ξ * (∫ x, f x) * ∫ x, g x) →
        Nonempty (ShellInput T ω ν ch d ξ)) : AuxiliaryTransfer := by
  intro T hl ho ω ν ch d r hd hr hr0 vac rules per exp ξ hξ f g hs
  obtain ⟨I⟩ := H T hl ho ω ν ch d r hd hr hr0 vac rules per exp ξ hξ
  rw [I.pair f g hs, same hl vac.four I]

end LatticeGap.U17
