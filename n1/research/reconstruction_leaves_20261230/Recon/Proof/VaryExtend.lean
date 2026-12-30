import Recon.Proof.VaryBound
import Recon.Proof.AlgLaws
import Recon.Proof.FieldApprox

/-! # The variation as an operator on all smooth vectors -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Sectors Recon

namespace Recon.Charge

variable {T : Theory}

/-- The vectors of words with compact tests. -/
def W (T : Theory) : Submodule ℂ T.U.smooth := (cpt T).map (vec (whole T))

theorem local_le : T.localVectors ≤ W T := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨Finsupp.single l 1, Finsupp.single_mem_supported ℂ _ hl, ?_⟩
  rw [vec_single, one_smul]; rfl

theorem W_stable (hF : Fields T) : LocalCore.Stable T.U (W T) := by
  rintro _ ⟨X, hX, rfl⟩ y
  exact ⟨shift T y X, shift_mem y hX, Subtype.ext (vec_shift (F := whole T) hF y X)⟩

theorem W_total (hF : Fields T) : LocalCore.Total T.U (W T) := by
  refine Metric.dense_iff.2 fun v r r0 => ?_
  obtain ⟨w, hw⟩ := AlgProof.smooth_dense (T := T) v (half_pos r0)
  obtain ⟨u, hu, h⟩ := hF.cyclic w 0 _ (half_pos r0)
  refine ⟨(u : T.H), ?_, ⟨u, local_le hu, rfl⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  rw [StCore.energy_zero, Submodule.coe_sub] at h
  calc _ = ‖(v - w) + ((w : T.H) - u)‖ := by rw [sub_add_sub_cancel]
    _ < r := by linarith [norm_add_le (v - w) ((w : T.H) - u)]

/-- Words with compact tests approximate a smooth vector in all energies at once. -/
theorem words (hF : Fields T) (v : T.U.smooth) : ∃ X : ℕ → Combo T, (∀ n, X n ∈ cpt T) ∧
    ∀ k, Tendsto (fun n => (T.U.energy k (vec (whole T) (X n)) : T.H)) atTop (𝓝 (T.U.energy k v : T.H)) := by
  obtain ⟨u, hu⟩ := StCore.approx T.U (W_stable hF) (W_total hF) v
  choose X hX e using fun n => (u n).2
  refine ⟨X, hX, fun k => tendsto_iff_norm_sub_tendsto_zero.2 ((hu k).congr fun n => ?_)⟩
  rw [map_sub, Submodule.coe_sub, norm_sub_rev, e]

theorem laws (hF : Fields T) : LatticeDag.FieldNodes.FieldLaws T := ⟨hF.field_bound, hF.field_star, hF.field_der, hF.field_trans⟩

/-- An operator with energy bounds takes convergence in all energies to convergence. -/
theorem lim_of {d : Module.End ℂ T.L} {Q : Module.End ℂ T.U.smooth} (h : Implements T d Q) {x : ℕ → T.U.smooth} {y : T.U.smooth}
    (hx : ∀ k, Tendsto (fun n => (T.U.energy k (x n) : T.H)) atTop (𝓝 (T.U.energy k y : T.H))) (k : ℕ) :
    Tendsto (fun n => (T.U.energy k (Q (x n)) : T.H)) atTop (𝓝 (T.U.energy k (Q y) : T.H)) := by
  obtain ⟨-, C, -, b⟩ := h
  have t := (tendsto_iff_norm_sub_tendsto_zero.1 (hx (k + 1))).const_mul C
  rw [mul_zero] at t
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t)
  simpa only [map_sub, Submodule.coe_sub] using b k (x n - y)

/-- **N7.** -/
theorem extendVary : ExtendVary := by
  intro T hF hR d C C0 b
  have z {X Y : Combo T} (hX : X ∈ cpt T) (hY : Y ∈ cpt T) (e : vec (whole T) X = vec (whole T) Y) :
      vec (whole T) (vary d X) = vec (whole T) (vary d Y) := by
    have := b 0 (X - Y) (Submodule.sub_mem _ hX hY)
    rw [map_sub (vary d), map_sub (vec (whole T)), map_sub (vec (whole T)), e, sub_self, map_zero, StCore.energy_zero, Submodule.coe_zero, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (Subtype.ext (norm_le_zero_iff.1 this))
  choose g hg e using fun w : W T => w.2
  let A : W T →ₗ[ℂ] T.U.smooth :=
    { toFun := fun w => vec (whole T) (vary d (g w))
      map_add' := fun v w => by
        rw [z (hg _) (Submodule.add_mem _ (hg v) (hg w)) (by rw [e, map_add, e, e]; rfl), map_add, map_add]
      map_smul' := fun a w => by
        rw [z (hg _) (Submodule.smul_mem _ a (hg w)) (by rw [e, map_smul, e]; rfl), map_smul, map_smul]; rfl }
  obtain ⟨Q, hQ, q⟩ := coreExtend T.H T.U (W T) (W_stable hF) (W_total hF)
    (by rintro μ _ ⟨X, hX, rfl⟩; exact ⟨mom μ X, mom_cpt μ hX, vecMom T hF μ X⟩)
    (fun w _ => by simpa [PoincareRep.energy] using energy_mono hR.spectrum zero_le_one w)
    (fun μ w _ => Fib.momentumBound T.H T.U hR.spectrum μ w) A 1 (fun _ => C)
    (fun w => ⟨_, vary_cpt d (hg w), rfl⟩) (fun _ => C0) (fun k w => by simpa only [e] using b k _ (hg w))
  exact ⟨Q, fun X hX => (hQ ⟨_, X, hX, rfl⟩).trans (z (hg _) hX (e _)), C, C0, q⟩

/-- **N8.** -/
theorem varyRule : VaryRule := by
  intro T hF d Q hQ
  have o : word (whole T) [] = T.Ω := by simp [Sectors.word]
  refine ⟨?_, fun V h => LinearMap.ext fun v => ?_⟩
  · have := hQ.1 (Finsupp.single [] 1) (Finsupp.single_mem_supported ℂ _ (by simp))
    rwa [vary_nil, map_zero, vec_single, one_smul, o] at this
  have z (u : T.U.smooth) : (T.U.energy 0 u : T.H) = u := by rw [StCore.energy_zero]
  -- compact tests, all vectors
  have c (g : Test) (hg : HasCompactSupport g) (v : T.U.smooth) :
      (Q (T.field V g v) : T.H) - T.field (T.par V) g (Q v) = T.field (d V) g v := by
    obtain ⟨X, hX, x⟩ := words hF v
    have t1 := lim_of hQ (fun k => field_lim_vector (laws hF) V g x k) 0
    have t2 := field_lim_vector (laws hF) (T.par V) g (fun k => lim_of hQ x k) 0
    have t3 := field_lim_vector (laws hF) (d V) g x 0
    simp only [z] at t1 t2 t3
    refine tendsto_nhds_unique (t1.sub t2) (t3.congr fun n => ?_)
    have a : T.field V g (vec (whole T) (X n)) = vec (whole T) (op V g (X n)) := (vec_op (whole T) V g _).symm
    rw [a, hQ.1 _ (op_mem hg (hX n)), hQ.1 _ (hX n), vary_op, map_add, vec_op, vec_op, Submodule.coe_add]
    exact (add_sub_cancel_right _ _).symm
  obtain ⟨u, hu, cu⟩ := Recon.exists_cut h
  have t1 : Tendsto (fun t => (Q (T.field V (u t) v) : T.H)) (𝓝[>] 0) (𝓝 (Q (T.field V h v) : T.H)) := by
    obtain ⟨-, C, -, b⟩ := hQ
    have t := (tendsto_iff_norm_sub_tendsto_zero.1 (field_lim_energy (laws hF) V hu v 1)).const_mul C
    rw [mul_zero] at t
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) t)
    simpa only [map_sub, Submodule.coe_sub, StCore.energy_zero, zero_add] using b 0 (T.field V (u s) v - T.field V h v)
  refine Subtype.ext (tendsto_nhds_unique (t1.sub (field_lim (laws hF) (T.par V) hu (Q v))) ((field_lim (laws hF) (d V) hu v).congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (c _ (cu s hs).1 v).symm

/-- **N9.** -/
theorem adjointAll : AdjointAll := by
  intro T hF d d' Q Q' hQ hQ' h v w
  obtain ⟨X, hX, x⟩ := words hF v
  obtain ⟨Y, hY, y⟩ := words hF w
  have z (u : T.U.smooth) : (T.U.energy 0 u : T.H) = u := by rw [StCore.energy_zero]
  have t1 := (y 0).inner (𝕜 := ℂ) (lim_of hQ' x 0)
  have t2 := ((lim_of hQ y 0).inner (𝕜 := ℂ) (x 0)).neg
  simp only [z] at t1 t2
  refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
  rw [hQ.1 _ (hY n), hQ'.1 _ (hX n), h _ (hX n) _ (hY n)]


end Recon.Charge

#print axioms Recon.Charge.extendVary
#print axioms Recon.Charge.varyRule
#print axioms Recon.Charge.adjointAll
