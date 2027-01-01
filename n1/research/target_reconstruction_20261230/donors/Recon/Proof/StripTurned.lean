import Recon.Compose.Fixed

/-! # The node `StripTurned`: turned labels, and the bound on the closed strip

The bound: `⟪u, q (s + τ)⟫ = ⟪U(-s) u, q τ⟫`, first for real `τ`, then in the strip. So the supremum over the strip is the supremum over one segment. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon.StripT

open Fixed hiding op

variable {T : Theory}

/-- A turned label is a finite sum of fixed labels with entire coefficients. -/
theorem label (hL : LabelSpaces T) (hR : LabelRotations T) (V : T.L) :
    ∃ (d : ℕ) (b : Fin d → T.L) (p : Fin d → ℂ → ℂ), (∀ i, Differentiable ℂ (p i)) ∧ ∀ t, T.rot (bz t, bz t) V = ∑ i, p i t • b i := by
  obtain ⟨n, hn⟩ := hL.dim_top V
  haveI := hL.dim_finite n
  let b := Module.finBasis ℂ (T.dim n)
  choose c hc using fun i => LinearMap.exists_extend (b.coord i)
  choose p hp using fun i => hR.rot_poly V (c i)
  refine ⟨_, fun i => (b i : T.L), fun i t => c i (T.rot (bz t, bz t) V), fun i => ?_, fun t => ?_⟩
  · simp only [hp]
    have e (j : Bool × Fin 2 × Fin 2) : Differentiable ℂ fun t => if j.1 then (bz t).1 j.2.1 j.2.2 else (bz t).1 j.2.1 j.2.2 := by
      simp only [ite_self]
      obtain ⟨_, i, j⟩ := j
      fin_cases i <;> fin_cases j <;> simp [bz]
    induction p i using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simpa [Pi.add_def] using hf.add hg
    | mul_X f j hf => simpa [Pi.mul_def] using hf.mul (e j)
  · have e := congrArg Subtype.val (b.sum_repr ⟨T.rot (bz t, bz t) V, hR.rot_dim _ _ _ hn⟩)
    rw [Submodule.coe_sum] at e
    refine e.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Submodule.coe_smul]
    exact congrArg (· • (b i : T.L)) (LinearMap.congr_fun (hc i) ⟨T.rot (bz t, bz t) V, hR.rot_dim _ _ _ hn⟩).symm

/-- The vector on the strip, with turned labels. -/
theorem vector (sw : StripWord) (hT : Core T) (hL : LabelSpaces T) (hR : LabelRotations T) {n : ℕ} (V : Fin n → T.L) {h : Fin n → Test} (hw : Wedge h) :
    ∃ q : ℂ → T.H, ContinuousOn q cl ∧ ∀ u ∈ Inv T, DifferentiableOn ℂ (fun t => ⟪u, q t⟫_ℂ) Fixed.op ∧
      ∀ t ∈ edge, ∀ h', Carried t h h' → ⟪u, q t⟫_ℂ = ⟪u, (wd T (fun j => T.rot (bz t, bz t) (V j)) h' : T.H)⟫_ℂ := by
  classical
  choose d b p hp e using fun j => label hL hR (V j)
  choose W _ hW using fun k : ∀ j, Fin (d j) => sw T hT n fun j => b j (k j)
  choose q qc hq using fun k => hW k h hw
  refine ⟨fun t => ∑ k : ∀ j, Fin (d j), (∏ j, p j (k j) t) • q k t, ?_, fun u hu => ⟨?_, fun t ht h' c => ?_⟩⟩
  · exact continuousOn_finsetSum _ fun k _ => (continuous_finsetProd _ fun j _ => (hp j (k j)).continuous).continuousOn.smul (qc k)
  · simp only [inner_sum, inner_smul_right]
    exact DifferentiableOn.fun_sum fun k _ => (Differentiable.fun_finsetProd fun j _ => hp j (k j)).differentiableOn.mul (hq k u hu).1
  · rw [← form_apply]
    simp only [e, inner_sum, inner_smul_right]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, form_apply, (hq k u hu).2.2 t ht h' c]

theorem shift_cl {t : ℂ} (s : ℝ) (h : t ∈ cl) : (s : ℂ) + t ∈ cl := by simpa [cl] using h

theorem shift_op {t : ℂ} (s : ℝ) (h : t ∈ Fixed.op) : (s : ℂ) + t ∈ Fixed.op := by simpa [Fixed.op] using h

theorem _root_.Recon.Fixed.stripTurned_of (sw : StripWord) (sf : StripFacts) : StripTurned := by
  intro T hL hR hF hr n V h hw u hu
  obtain ⟨q, qc, hq⟩ := vector sw ⟨hF.vacuum_norm, hF.vacuum_trans, ⟨hF.field_bound, hF.field_star, hF.field_trans⟩, hr.spectrum⟩ hL hR V hw
  have move (s : ℝ) (t : ℂ) (ht : t ∈ cl) : ⟪u, q (s + t)⟫_ℂ = ⟪T.U.lor (bz s)⁻¹ u, q t⟫_ℂ := by
    have hv := inv_lor hu (bz s)⁻¹
    refine sub_eq_zero.1 (sf.1 (fun t => ⟪u, q (s + t)⟫_ℂ - ⟪T.U.lor (bz s)⁻¹ u, q t⟫_ℂ) ?_ ?_ (fun τ => ?_) t ht)
    · exact (continuousOn_const.inner (qc.comp (by fun_prop) fun t ht => shift_cl s ht)).sub (continuousOn_const.inner qc)
    · exact ((hq u hu).1.comp (by fun_prop) fun t ht => shift_op s ht).sub (hq _ hv).1
    · have c : Carried ((s : ℂ) + τ) h fun j => GoT.pb (bz s) (GoT.pb (bz τ) (h j)) := fun x y e j => by
        rw [← ofReal_add, cb_real] at e
        rw [re4_inj e j, ofReal_add, bz_add, ← GoT.Lorentz.lorentz_mul, pb_apply, pb_apply]
      have m : (s : ℂ) + τ ∈ edge := by rw [← ofReal_add]; exact edge_real _
      rw [(hq u hu).2 _ m _ c, (hq _ hv).2 _ (edge_real τ) _ (carried_real τ h),
        ← (T.U.lor (bz s)).inner_map_map (T.U.lor (bz s)⁻¹ u), lor_inv, lor_wd hr _ (bz_conj s)]
      simp only [rot_rot, sub_self]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn (f := fun θ : ℝ => q (θ * I))
    (qc.comp (by fun_prop) fun θ hθ => by simpa [cl] using hθ)
  refine ⟨fun t => ⟪u, q t⟫_ℂ, continuousOn_const.inner qc, (hq u hu).1, ⟨‖u‖ * M, fun t ht => ?_⟩, (hq u hu).2⟩
  have e : t = (t.re : ℝ) + (t.im : ℝ) * I := (re_add_im t).symm
  have i : ((t.im : ℝ) : ℂ) * I ∈ cl := by simpa [cl] using ht
  simp only
  rw [e, move _ _ i]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (hM _ ht) (norm_nonneg _)

end Recon.StripT
