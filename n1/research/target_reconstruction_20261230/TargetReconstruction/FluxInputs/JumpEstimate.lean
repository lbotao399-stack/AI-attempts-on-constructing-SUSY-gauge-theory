import TargetReconstruction.FluxInputs.JumpBand
import TargetReconstruction.FluxInputs.JumpCut
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

variable {i : Fin k} {p : P k} {s τ ρ r d e : ℝ} {y : Space} {l : ℝ → ℝ}
  {J : Fin 4 → V} {D : V →ₗ[ℂ] V} {b : X → ℝ}

/-- Spatial flux through the strip is bounded by its thickness times a compact bound. -/
theorem spatial_estimate (H : Data o G T J D b τ ρ r) (i : Fin k) (u : Fin k → V)
    {K : Set (P k)} (hk : IsCompact K)
    (hb : ∀ p ∈ K, ∀ s ∈ Icc (-τ) τ, ∃ y, Band i p s τ ρ d y) (μ : Fin 4) :
    ∃ M : ℝ, ∀ p ∈ K, ∀ s ∈ Icc (-τ) τ, ∀ e : ℝ, 0 < e → 2*e ≤ d →
      ∀ l, Window e l →
        ‖-I * total o T (J μ) i u p s l (db b μ) I‖ ≤ M * e := by
  obtain ⟨M,hM⟩ := bound H i u hk hb μ
  refine ⟨M * 4 * volume.real (tsupport (db b μ)),fun p hp s hs e ep he l L => ?_⟩
  rw [norm_mul,norm_neg,norm_I,one_mul]
  let A := Icc (-(2*e)) (2*e) ×ˢ tsupport (db b μ)
  have ka : IsCompact A := isCompact_Icc.prod (db_compact H.compact μ)
  let F := fun x : ℝ × X => (l x.1 : ℂ) * (db b μ x.2 : ℂ) * valAt o T (J μ) i u p s I x
  have e' : (∫ x in A, F x) = total o T (J μ) i u p s l (db b μ) I := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_cases hl : x.1 ∈ tsupport l
    · have h : x.2 ∉ tsupport (db b μ) := fun h => hx ⟨L.small hl,h⟩
      simp [F,image_eq_zero_of_notMem_tsupport h]
    · simp [F,image_eq_zero_of_notMem_tsupport hl]
  rw [← e']
  have h (x) (hx : x ∈ A) : ‖F x‖ ≤ M := by
    unfold F
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (L.bound x.1)).trans
      (hM p hp s hs x.1 ((abs_le.mpr hx.1).trans he) x.2 hx.2)
  refine (norm_setIntegral_le_of_norm_le_const ka.measure_lt_top h).trans ?_
  have em : volume.real A = volume.real (Icc (-(2*e)) (2*e)) * volume.real (tsupport (db b μ)) := by
    change (volume.prod volume A).toReal = _
    rw [Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  rw [em,Real.volume_real_Icc,max_eq_left (by linarith)]
  exact le_of_eq (by ring)

/-- Off the wall, the signed slices are precisely the two terms of the jump. -/
theorem endpoint (o : Ops V) (T : Theory V) (v : V) (b : X → ℝ) (i : Fin k) (u : Fin k → V)
    (hi : p i = fun μ => (y μ : ℂ)) (s : ℝ) (he : 0 < e) :
    slice o T v i u p s b e - slice o T v i u p s b (-e) =
    (∫ ξ, (b ξ : ℂ) * leftOf T v i u p (event ξ (s - e * I))) -
    (∫ ξ, (b ξ : ℂ) * rightOf o T v i u p (event ξ (s + e * I))) := by
  have hp : 0 < gap i (curve p s e I) := by rw [curve_gap hi]; simpa
  have hn : gap i (curve p s (-e) I) < 0 := by rw [curve_gap hi]; simpa
  have ev1 (ξ : X) : ev ξ ((e:ℂ)+I*s) = event ξ (s - e*I) := by
    unfold ev
    congr 1
    ring_nf; simp [I_sq]
  have ev2 (ξ : X) : ev ξ ((↑(-e):ℂ)+I*s) = event ξ (s + e*I) := by
    unfold ev
    congr 1
    push_cast; ring_nf; simp [I_sq]
  simp only [slice,valAt,joined,if_pos hp,if_neg hn.not_gt,if_pos hn]
  simp only [curve,along_I,ev1,ev2]


end TargetReconstruction.Flux.Jump
end
