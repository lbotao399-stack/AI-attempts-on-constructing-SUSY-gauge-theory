import Recon.Proof.HalfSpectrum

/-! # The node `WordHeat`

`f(P) e^{-izH} u(z)` is constant (`Half.fam`, as in `HalfSpectrum`), so `f(P) e^{σH} [F'] = f(P) [F]` for each symbol `f` with compact support.
With `f = e^{-σp⁰} g` this is `g(P) [F'] = g(P) e^{-σH} [F]`, and the operators `g(P)` separate the vectors. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- Symbols that agree on the cone give the same operator. -/
theorem smear_congr_cone {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H)
    (sp : U.SpectrumIn forwardCone) {f g : Test} (h : ∀ p ∈ forwardCone, PoincareRep.symbol f p = PoincareRep.symbol g p) :
    Band.smear U f = Band.smear U g := by
  ext v
  rw [← sub_eq_zero, ← Band.smear_sub]
  have := GoT.Proof.SymbolBound H U forwardCone Band.isClosed_forwardCone sp (f - g) 0
    (fun p hp => by rw [Band.symbol_sub, h p hp, sub_self, norm_zero]) v
  exact norm_le_zero_iff.mp (by simpa using! this)

/-- If `t ↦ e^{itH} v` continues to the upper half plane, its value at `iσ` is `e^{-σH} v`. -/
theorem heat_of_continuation {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H)
    (sp : U.SpectrumIn forwardCone) {κ : ℝ → Test} (hκ : IsHeat κ) {v : H} {u : ℂ → H} (c : ContinuousOn u {z | 0 ≤ z.im})
    (d : DifferentiableOn ℂ u {z | 0 < z.im}) (r : ∀ t : ℝ, u t = U.trans (t • e0) v) {σ : ℝ} (hσ : 0 < σ) :
    u (σ * I) = Band.smear U (κ σ) v := by
  obtain ⟨β, b, e⟩ := hκ
  have key (f : Test) (hf : HasCompactSupport f) :
      Band.smear U (Band.ofSym (Half.fam f hf (σ * I))) (u (σ * I)) = Band.smear U (Band.ofSym f) v := by
    have dW : Differentiable ℂ fun z => Band.smear U (Band.ofSym (Half.fam f hf z)) := fun z => (Half.hasDerivAt U f hf z).differentiableAt
    refine ext_inner_left ℂ fun w => sub_eq_zero.mp ?_
    refine halfPlane (fun z => ⟪w, Band.smear U (Band.ofSym (Half.fam f hf z)) (u z)⟫_ℂ - ⟪w, Band.smear U (Band.ofSym f) v⟫_ℂ) ?_ ?_ (fun t => ?_)
      (σ * I) (by simpa using hσ.le)
    · exact (continuousOn_const.inner (dW.continuous.continuousOn.clm_apply c)).sub continuousOn_const
    · exact ((innerSL ℂ w).differentiable.comp_differentiableOn (dW.differentiableOn.clm_apply d)).sub_const _
    · rw [r, Half.real_axis, sub_self]
  have z (g : Test) (hg : HasCompactSupport g) : Band.smear U (Band.ofSym g) (u (σ * I) - Band.smear U (κ σ) v) = 0 := by
    have k := key (Half.fam g hg (-(σ * I))) hg.mul_left
    have a : Half.fam (Half.fam g hg (-(σ * I))) hg.mul_left (σ * I) = g := by
      ext p
      rw [Half.fam_apply, Half.fam_apply, ← mul_assoc, ← Complex.exp_add]
      convert one_mul (g p)
      rw [Complex.exp_eq_one_iff]
      exact ⟨0, by push_cast; ring⟩
    rw [a] at k
    rw [map_sub, k, ← Band.smear_conv, sub_eq_zero]
    refine congrArg (fun T : H →L[ℂ] H => T v) (smear_congr_cone U sp fun p hp => ?_)
    rw [Band.symbol_conv, Band.symbol_ofSym, Band.symbol_ofSym, Half.fam_apply, e σ hσ, b p hp, one_mul, mul_comm]
    congr 2
    push_cast
    linear_combination (σ * p 0 : ℂ) * I_mul_I
  exact sub_eq_zero.mp (Band.eq_zero_of_smear U fun f => Half.of_compact U (S := ∅) (fun g hg _ => z g hg) f (Set.disjoint_empty _))

/-- **The node `WordHeat`.** -/
theorem wordHeat : WordHeat Label := by
  classical
  intro S G o _ K U a sp κ hκ σ hσ F F' pF mF
  let Ft : ℝ → Wd Label := fun t => if t = σ then F' else F.map fun p => (p.1, SchwartzMap.compSubConstCLM ℂ (t • e0) p.2)
  have mt : ∀ t ≥ 0, Moved (t • e0) F (Ft t) := fun t _ => by
    by_cases h : t = σ
    · subst h; simpa [Ft] using mF
    · simp only [Ft, if_neg h]
      rw [Moved, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun p _ => ⟨rfl, fun x => by simp⟩
  obtain ⟨u, uc, ud, ur, ui⟩ := a.time F Ft pF mt
  rw [← heat_of_continuation U sp hκ uc ud ur hσ, ui σ hσ.le]
  simp [Ft]

end Recon
