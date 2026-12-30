import Recon.Proof.WeightTools

/-!
# Averages of free vectors

By `Free3.same` the free vectors of dimension `N` are labels. First the part of right weight zero, by a finite combination of torus elements whose
coefficients add to one, then the average over the left rotations in the fields of right weight zero.
-/

noncomputable section

open GoT.Theory GoT.WardLib LatticeGap LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Free

theorem meanLim : Mean → MeanLim := by
  intro mean M T F h sp ro N L v hv
  haveI := sp.dim_finite N
  obtain ⟨e, he⟩ := h.same N
  let L' : Submodule ℂ T.L := (L.comap e.toLinearMap).map (T.dim N).subtype
  have mem (W : T.dim N) : (W : T.L) ∈ L' ↔ e W ∈ L :=
    ⟨fun ⟨W', a, b⟩ => by rwa [← show W' = W from Subtype.ext b], fun a => ⟨W, a, rfl⟩⟩
  let V : T.L := e.symm v
  have hV : V ∈ T.dim N := Subtype.coe_prop _
  have cl A z : T.rot (A, Sl2.dg z) V - V ∈ L' := by
    refine (mem (⟨_, ro.rot_dim (A, Sl2.dg z) N V hV⟩ - e.symm v)).2 ?_
    rw [map_sub, he (A, Sl2.dg z) (e.symm v) _ rfl, e.apply_symm_apply]; exact hv A z
  obtain ⟨S, a, one, wt⟩ := projector (right_poly ro) (T.dim N) (fun A v hv => ro.rot_dim _ _ _ hv) 0
  simp only [ch, zpow_zero, Units.val_one, mul_one] at one
  let V₁ := ∑ z ∈ S, a z • right T (Sl2.dg z) V
  have m₁ : V₁ ∈ RWt T N 0 := ⟨Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (ro.rot_dim _ _ _ hV), wt V hV⟩
  have c₁ A : left T A V₁ - V ∈ L' := by
    have : left T A V₁ - V = ∑ z ∈ S, a z • (T.rot (A, Sl2.dg z) V - V) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, one, one_smul, V₁, map_sum, map_smul, left_apply, right_apply, rot_mul]
      simp
    rw [this]; exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (cl A z)
  have c₀ : V₁ - V ∈ L' := by simpa using c₁ 1
  haveI := rw_finite sp N 0
  obtain ⟨V', m', k, fix⟩ := mean T.L (left T) (left_poly ro) (RWt T N 0) L' inferInstance (fun A v => rw_left ro A) V₁ m₁
    fun A => by simpa using sub_mem (c₁ A) c₀
  have tr (g) (f : T.rot g V' = V') : M.rot N g (e ⟨V', m'.1⟩) = e ⟨V', m'.1⟩ := (he g ⟨V', m'.1⟩ ⟨V', m'.1⟩ f.symm).symm
  refine ⟨e ⟨V', m'.1⟩, ?_, fun A => tr _ (fix A), fun z => ?_⟩
  · have := (mem (⟨V', m'.1⟩ - e.symm v)).1 (by simpa using add_mem k c₀)
    rwa [map_sub, e.apply_symm_apply] at this
  · rw [pow_zero, one_smul]; exact tr _ (by simpa using m'.2 z)

example : Mean → MeanLim := meanLim

end Recon.Free
