import LatticeDag.XiKernel
import Recon.Proof.MovesOfWords

/-! # The node `SpinWords`

A rotation `(B, B̄)` keeps the time. So the turned word is at positive times, and its average is the average over the turned points. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

theorem euc_mink (x : E4) : euc x = (x 0 : ℂ) • (1 : M2) - I • mink (rp (euclid (fun _ : Fin 1 => x) 0)) := by
  rw [Plane.euc_entries, Plane.mink_entries]
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [rp, euclid]

theorem mink_time (x : E4) : mink (ip (euclid (fun _ : Fin 1 => x) 0)) = (x 0 : ℂ) • (1 : M2) := by
  rw [Plane.mink_entries]
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [ip, euclid]

/-- At Euclidean points the rotation of the Euclidean space is the Lorentz map. -/
theorem euclid_spin {B B' : SL2} (e : B'.1 = B.1.map conj) (u : B.1 ∈ unitaryGroup (Fin 2) ℂ) {x x' : E4}
    (h : euc x' = B.1 * euc x * B'.1ᵀ) :
    x' 0 = x 0 ∧ rp (euclid (fun _ : Fin 1 => x') 0) = lorentz B (rp (euclid (fun _ : Fin 1 => x) 0)) ∧
      ip (euclid (fun _ : Fin 1 => x') 0) = lorentz B (ip (euclid (fun _ : Fin 1 => x) 0)) := by
  have t : B'.1ᵀ = B.1ᴴ := by rw [e]; rfl
  have uu : B.1 * B.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u
  have uu' : B.1ᴴ * B.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp u
  have tr (y : E4) : (euc y).trace = 2 * (y 0 : ℂ) := by
    rw [Plane.euc_entries, Matrix.trace_fin_two_of]; ring
  have t0 : x' 0 = x 0 := by
    have := congrArg Matrix.trace h
    rw [t, Matrix.trace_mul_cycle, uu', one_mul, tr, tr] at this
    exact_mod_cast mul_left_cancel₀ two_ne_zero this
  refine ⟨t0, Lorentz.mink_inj ?_, Lorentz.mink_inj ?_⟩
  · rw [mink_lorentz]
    rw [euc_mink, euc_mink x, t, t0, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, uu,
      sub_right_inj, Matrix.mul_smul, Matrix.smul_mul] at h
    exact smul_right_injective _ I_ne_zero h
  · rw [mink_lorentz, mink_time, mink_time, t0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, uu]

theorem spinWords : SpinWords Label := by
  intro S G o ax K U Ω φ a q c κ hκ A hA av B B' e u k V f p y
  have u' : B'.1 ∈ unitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    have := congrArg Matrix.transpose (Matrix.mem_unitaryGroup_iff.mp u)
    rw [Matrix.star_eq_conjTranspose, Matrix.transpose_mul, Matrix.transpose_one] at this
    have s : star (B.1.map conj) = B.1ᵀ := by ext i j; simp [Matrix.star_apply]
    rw [e, s]; exact this
  obtain ⟨R, hR⟩ := Xi.exists_rotation B B' u u'
  let W : Fin k → Label := fun j => o.rot (B, B') (V j)
  let g : Fin k → Test := fun j => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv (f j)
  have gR (j) (x : E4) : g j (R x) = f j x := by
    change f j (R.symm (R x)) = _; rw [R.symm_apply_apply]
  have T : Turned o B B' (word V f) (word W g) := by
    rw [Turned, word, word, List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_ofFn]
    refine ⟨rfl, fun x x' h => ?_⟩
    obtain rfl : x' = R x := Plane.euc_inj' (h.trans (hR x).symm)
    exact gR _ x
  have time (x) : R x 0 = x 0 := (euclid_spin e u (hR x)).1
  obtain ⟨cf, sf⟩ := later_of_positive p
  have supp (j) : ∀ x ∈ tsupport (g j), R.symm x ∈ tsupport (f j) := fun x hx =>
    FieldNodes.tsupport_preimage (f j) R.symm.continuous hx
  have p' : Positive (word W g) := by
    have two := p.1.2
    rw [word, List.pairwise_ofFn] at two
    have t' (x) : R.symm x 0 = x 0 := by rw [← time (R.symm x), R.apply_symm_apply]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hr
      exact (cf j).comp_homeomorph R.symm.toHomeomorph
    · rw [word, List.pairwise_ofFn]
      intro i j ij x hx z hz
      rw [← t' x, ← t' z]
      exact two ij _ (supp i x hx) _ (supp j z hz)
    · intro r hr x hx
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hr
      rw [← t' x]
      exact p.2 (V j, f j) (by rw [word, List.mem_ofFn]; exact ⟨j, rfl⟩) _ (supp j x hx)
  rw [a.spin B B' _ _ u e p T, inner_word hA (av k W) p' y]
  have mp : MeasurePreserving (fun (x : Fin k → E4) j => R (x j)) volume volume :=
    volume_preserving_pi fun _ => R.measurePreserving
  let E : (Fin k → E4) ≃ᵐ (Fin k → E4) := MeasurableEquiv.piCongrRight fun _ => R.toHomeomorph.toMeasurableEquiv
  have mp' : MeasurePreserving E volume volume := mp
  rw [← mp'.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (∏ j, g j (R (x j))) * ⟪y, (A k W (euclid fun j => R (x j)) : K.H)⟫_ℂ = (∏ j, f j (x j)) * ⟪y, (A k W (clor B (euclid x)) : K.H)⟫_ℂ
  have pt : (euclid fun j => R (x j)) = clor B (euclid x) := by
    funext j μ
    obtain ⟨-, r, i⟩ := euclid_spin e u (hR (x j))
    change _ = (lorentz B (rp (euclid (fun _ : Fin 1 => x j) 0)) μ : ℂ) + (lorentz B (ip (euclid (fun _ : Fin 1 => x j) 0)) μ : ℂ) * I
    rw [← r, ← i]
    exact (Complex.re_add_im _).symm
  rw [pt]
  simp only [gR]

end Recon
