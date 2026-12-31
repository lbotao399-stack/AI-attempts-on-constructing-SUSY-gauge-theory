import TargetReconstruction.FluxInputs.LatticeParts
import TargetReconstruction.FluxInputs.LatticeKernel
import TargetReconstruction.FluxInputs.LatticeSum

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Ω : T.domain} {J : V} {D : V →ₗ[ℂ] V}

/-- The Minkowski square is negative if one spatial difference exceeds the time difference. -/
theorem spacelike (z : Space) (i : Fin 3) (h : |z 3| < |z i.castSucc|) :
    lorentzForm z z < 0 := by
  have e : lorentzForm z z = -(∑ i : Fin 3, z i.castSucc ^ 2) + z 3 ^ 2 := by
    simp [lorentzForm, metric, Fin.sum_univ_four, Fin.sum_univ_three, Fin.castSucc]
    ring
  rw [e]
  have b := Finset.single_le_sum (f := fun j : Fin 3 => z j.castSucc ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  linarith [sq_lt_sq.mpr h]

/-- Widely separated translates of tests in a fixed ball are spacelike. -/
theorem far {ρ : ℝ} {N : ℕ} (hn : 4 * ρ ≤ N)
    {f g : Test} (hf : ∀ x ∈ tsupport f, ‖x‖ ≤ ρ) (hg : ∀ y ∈ tsupport g, ‖y‖ ≤ ρ)
    {m n : Z} (h : n ∉ near N m) :
    ∀ x ∈ tsupport (tr m f), ∀ y ∈ tsupport (tr n g), lorentzForm (x-y) (x-y) < 0 := by
  intro x hx y hy
  have a : x - inSpace (pt m) ∈ tsupport f :=
    map_mem_closure (f := fun z : Space => z - inSpace (pt m)) (by fun_prop) hx (fun _ hz => hz)
  have b : y - inSpace (pt n) ∈ tsupport g :=
    map_mem_closure (f := fun z : Space => z - inSpace (pt n)) (by fun_prop) hy (fun _ hz => hz)
  have ax (i) := (PiLp.norm_apply_le _ i).trans (hf _ a)
  have by' (i) := (PiLp.norm_apply_le _ i).trans (hg _ b)
  rw [mem_near, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply spacelike (x-y) i
  have x0 := ax 3
  have y0 := by' 3
  have xi := ax i.castSucc
  have yi := by' i.castSucc
  simp only [PiLp.sub_apply, time_in, sub_zero, Real.norm_eq_abs, Pi.sub_apply] at x0 y0 xi yi hi ⊢
  change |x i.castSucc - space (inSpace (pt m)) i| ≤ ρ at xi
  change |y i.castSucc - space (inSpace (pt n)) i| ≤ ρ at yi
  rw [space_in] at xi yi
  have h0 : |x 3 - y 3| ≤ 2*ρ := (abs_sub _ _).trans (by linarith)
  have d := abs_le.mp xi
  have e := abs_le.mp yi
  rcases lt_abs.mp (lt_of_not_ge hi) with hh | hh
  · exact h0.trans_lt (lt_abs.mpr (Or.inr (by linarith)))
  · exact h0.trans_lt (lt_abs.mpr (Or.inl (by linarith)))

/-- Spatial translations compose by lattice addition. -/
theorem tr_add (m n : Z) (g : Test) : tr m (tr n g) = tr (m+n) g := by
  have e : inSpace (pt (m+n)) = inSpace (pt m) + inSpace (pt n) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change inSpace _ 3 = _
      simp only [PiLp.add_apply, show Fin.last 3 = 3 from rfl, time_in, add_zero]
    · simp [inSpace]
  ext x
  simp only [tr, SchwartzMap.compSubConstCLM_apply, e, sub_sub]

/-- The kernel on translates depends only on their difference. -/
theorem shift_K (W : Wightman o T) (hΩ : (Ω : T.H) = T.vacuum) (J : V) (g : Test) (m d : Z) :
    K W Ω J (tr (d+m) g) (tr m g) = K W Ω J (tr d g) g := by
  rw [add_comm, ← tr_add]
  exact move W hΩ J _ _ _

/-- A cell has the same size at every lattice site. -/
theorem tr_size (W : Wightman o T) (hΩ : (Ω : T.H) = T.vacuum) (J : V) (g : Test) (m : Z) :
    size o T Ω J (tr m g) = size o T Ω J g := by
  rw [← diag W, ← diag W]
  exact congrArg Complex.re (move W hΩ J _ g g)

/-- The kernel row on the box about zero is the variation number. -/
theorem total (W : Wightman o T) (hΩ : (Ω : T.H) = T.vacuum) (hj : o.par J = -J)
    (hd : Commutes o T J D) {t : ℝ → ℝ} {g : Test} {τ ρ : ℝ} {N : ℕ}
    (ht : 0 ≤ τ) (bt : ∀ s ∈ tsupport t, ‖s‖ ≤ τ) (it : ∫ x, t x = 1)
    (hp : 0 ≤ ρ) (bg : ∀ x ∈ tsupport g, ‖x‖ ≤ ρ)
    (hg : ∀ x, g x = ↑(t (x 3) * χ (space x))) (hn : τ + 2*ρ < N) :
    ∑ d ∈ box N, K W Ω J (tr d g) g = number T (D (o.star J)) := by
  rw [← sum_left]
  refine row_value W hΩ hj hd ht hp hn ?_ bg ?_ ?_ (integral_cell hg it)
  · refine ⟨t, cut N, ?_, it, ?_, cut_compact _, fun x => by rw [sum_eval_tr hg, ofReal_mul]; rfl⟩
    · intro s hs
      by_contra e
      exact hs.not_ge (bt _ (subset_tsupport _ e))
    · intro y hy
      apply unity
      rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
      exact fun i => abs_le_of_sq_le_sq ((Finset.single_le_sum
        (f := fun j => y j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hy) (Nat.cast_nonneg _)
  · intro x; rw [sum_eval_tr hg, conj_ofReal]
  · intro x; rw [hg, conj_ofReal]

/-- Reflection of the summation box shows that the total is real. -/
theorem total_real (W : Wightman o T) (hΩ : (Ω : T.H) = T.vacuum) (J : V) (g : Test) (N : ℕ) :
    (∑ d ∈ box N, K W Ω J (tr d g) g).im = 0 := by
  rw [← conj_eq_iff_im, map_sum]
  have h (d : Z) (hd : d ∈ box N) : -d ∈ box N := by simpa [mem_box] using hd
  refine Finset.sum_nbij' Neg.neg Neg.neg h h (fun d _ => neg_neg d) (fun d _ => neg_neg d) ?_
  intro d _
  rw [herm, ← shift_K W hΩ J g d (-d), neg_add_cancel]
  have e : tr 0 g = g := by
    have e0 : inSpace (pt 0) = 0 := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [inSpace,pt,Fin.snoc]
    ext x
    simp [tr, e0]
  rw [e]

end
end TargetReconstruction.Flux.Lattice

