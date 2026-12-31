import Recon.Proof.OrbitSmooth

/-! # `OrbitCont`: the vector of a word is continuous in the motion of space

A motion of space keeps the times, so the moved words are at positive times. `‖v q - v p‖²` is a sum of four values of the Gram function. -/

noncomputable section

open scoped ContDiff ComplexConjugate InnerProductSpace Topology

open Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

namespace Recon.Orbit


theorem cj_unitary {A : SL2} (h : A.1 ∈ unitaryGroup (Fin 2) ℂ) : (cj A).1 ∈ unitaryGroup (Fin 2) ℂ := by
  have e : (cj A).1 = A.1.map conj := rfl
  rw [mem_unitaryGroup_iff'] at h ⊢
  have := congrArg (fun M : M2 => M.map conj) h
  simp only [Matrix.map_mul] at this
  rw [e]
  have hs : star (A.1.map conj) = (star A.1).map conj := by ext i j; simp [Matrix.star_apply]
  rw [hs, this]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- A motion of space keeps the time. -/
theorem tau_space {A : SL2} (h : A.1 ∈ unitaryGroup (Fin 2) ℂ) {y : E4} (hy : y 0 = 0) (x : E4) : tau (mot A (cj A) y) x = x 0 := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation A (cj A) h (cj_unitary h)
  have e : (cj A).1ᵀ = star A.1 := by ext i j; simp [cj, Matrix.star_apply]
  have t := euc_time (R x)
  have : ∑ i, euc (R x) i i = ∑ i, euc x i i := by
    change (euc (R x)).trace = (euc x).trace
    rw [hR, e, Matrix.trace_mul_cycle, mem_unitaryGroup_iff'.1 h, Matrix.one_mul]
  rw [this, euc_time] at t
  rw [tau_eq (hR x), PiLp.add_apply, hy]
  linarith

theorem mot_cont : Continuous fun p : SL2 × E4 => mot p.1 (cj p.1) p.2 := by
  have c (i j : Fin 2) : Continuous fun p : SL2 × E4 => p.1.1 i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  refine (continuous_pi fun i => continuous_pi fun j => c i j).prodMk
    (Continuous.prodMk (continuous_pi fun i => continuous_pi fun j => ?_) continuous_snd)
  exact Complex.continuous_conj.comp (c i j)

end Recon.Orbit

namespace Recon

open Orbit

theorem orbitCont_of (g : OrbitGram Label) : OrbitCont Label := by
  intro S G o ax K F pF Fp r p hp
  obtain ⟨Φ, hΦ⟩ := g S G o ax K F F pF pF
  let s : Set (SL2 × E4) := {p | p.1.1 ∈ unitaryGroup (Fin 2) ℂ ∧ p.2 0 = 0}
  let m (p : SL2 × E4) : Mot := mot p.1 (cj p.1) p.2
  have pos (q) (hq : q ∈ s) : Positive (Fp q) := by
    refine (positive_moved hq.1 (cj_unitary hq.1) (r q hq.1) pF.1.1).2 ?_
    simp only [PosAt, tau_space hq.1 hq.2]
    exact ⟨pF.1.2, pF.2⟩
  have h (q q') (hq : q ∈ s) (hq' : q' ∈ s) :=
    hΦ _ _ _ _ _ _ _ _ hq.1 (cj_unitary hq.1) hq'.1 (cj_unitary hq'.1) (r q hq.1) (r q' hq'.1) (pos q hq) (pos q' hq')
  have cΦ : ContinuousAt Φ (m p, m p) := (h p p hp hp).1.continuousAt
  have cm : Tendsto m (𝓝[s] p) (𝓝 (m p)) := (mot_cont.tendsto p).mono_left nhdsWithin_le_nhds
  have c0 : Tendsto (fun _ : SL2 × E4 => m p) (𝓝[s] p) (𝓝 (m p)) := tendsto_const_nhds
  have T := ((cΦ.tendsto.comp (cm.prodMk_nhds cm)).sub (cΦ.tendsto.comp (cm.prodMk_nhds c0))).sub
    ((cΦ.tendsto.comp (c0.prodMk_nhds cm)).sub (cΦ.tendsto.comp (c0.prodMk_nhds c0)))
  have N : Tendsto (fun q => ‖K.cls (Fp q) - K.cls (Fp p)‖ ^ 2) (𝓝[s] p) (𝓝 0) := by
    have := (Complex.continuous_re.tendsto _).comp T
    simp only [sub_self, Complex.zero_re] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
      (h q q hq hq).2, (h q p hq hp).2, (h p q hp hq).2, (h p p hp hp).2]
    rfl
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp N

end Recon
