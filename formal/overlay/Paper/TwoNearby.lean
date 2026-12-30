import Paper.TwoWitness
import Paper.PositiveReading

/-! # Simultaneous witnesses at every pair of sites

Work in a neighborhood of any positive lift of the flat field.
Continuity gives the finitely many shifted determinants at once.
A small change of the seam holonomy then gives the vacuum as well. -/

namespace Paper.PairFlip
open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

lemma section_self (W : GaugeField (N*2)) : Retained.insert (fermionLinks W) W = W := by
  funext ⟨y,i⟩
  by_cases h : ∃ x : Lattice N, fineSite x = y
  · obtain ⟨x,rfl⟩ := h
    rw [Retained.first,fermionLinks]
    group
  exact Retained.remaining _ _ _ _ h

theorem simultaneous (w : Weight N) {W : GaugeField (N*2)}
    (p : 0 < w.density W) (e : fermionLinks W = FlatMode.links cut)
    {S : Set (GaugeField (N*2))} (s : S ∈ 𝓝 W) :
    ∃ U ∈ S, 0 < w.density U ∧ (overlap cut (fermionLinks U)).det ≠ 0 ∧
      ∀ x y, 0 < reading cut (fermionLinks U) (positions x y) U := by
  let V := FlatMode.links cut
  let F := fun T => Retained.insert T W
  have c : Continuous F :=
    Retained.insert_continuous.comp (continuous_id.prodMk continuous_const)
  have r : F V = W := by rw [show V = fermionLinks W from e.symm]; exact section_self W
  have a : {T | F T ∈ S ∧ 0 < w.density (F T)} ∈ 𝓝 V := by
    apply c.continuousAt.preimage_mem_nhds (t:={U | U ∈ S ∧ 0 < w.density U})
    rw [r]
    exact inter_mem s (continuousAt_const.eventually_lt w.continuous.continuousAt p)
  have b : {T : GaugeField N | Regular T} ∈ 𝓝 V := by
    filter_upwards [a] with T h
    have t := w.regular (F T) h.2.ne'
    rwa [show fermionLinks (F T) = T from Retained.section_links T W] at t
  have d : ContinuousAt (overlap cut) V := (overlap_continuous cut).continuousAt b
  have g : ∀ᶠ T in 𝓝 V, ∀ x y, (overlap cut T - FlatMode.sample (sites x y)).det ≠ 0 := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    have h : Continuous fun M : FieldOp N => (M - FlatMode.sample (sites x y)).det :=
      (continuous_id.sub continuous_const).matrix_det
    exact (h.continuousAt.comp d).eventually_ne (FlatMode.sample_det cut _)
  obtain ⟨T,t,z⟩ := FlatMode.nearby cut (inter_mem (inter_mem a b) g)
  obtain ⟨⟨⟨h,i⟩,j⟩,k⟩ := interior_subset t
  have n : (overlap cut T).det ≠ 0 := by
    intro n
    have l := Berezin.square_norm _ (charge_overlap cut T j)
    rw [det_mul,n,mul_zero,norm_zero] at l
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr z)) l
  refine ⟨F T,h,i,?_⟩
  rw [show fermionLinks (F T) = T from Retained.section_links T W]
  exact ⟨n,fun x y => (weight cut T j _ (separate x y) (F T)).lt_of_ne
    (two_ne x y cut T j n (k x y) (F T)).symm⟩

end
end Paper.PairFlip
