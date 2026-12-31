import TargetReconstruction.Rotation.SplitPlace

/-! Transporting the measure to a signed coordinate axis. -/
namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


private def moment (d : Frame) (q : Space) : Space := WithLp.toLp 2 fun i =>
  (if i = d.π 3 then 1 else d.s (d.π.symm i)) * q (d.π.symm i)

private lemma moment_cone (d : Frame) {q : Space} (h : q ∈ ConeAt 3) :
    moment d q ∈ ConeAt (d.π 3) := by
  have e : moment d q (d.π 3) = q 3 := by simp [moment]
  refine ⟨by rw [e]; exact h.1, ?_⟩
  rw [e]
  apply le_trans (le_of_eq _) h.2
  symm
  refine Finset.sum_equiv d.π (by simp) fun i hi => ?_
  have a := (Finset.mem_erase.mp hi).1
  rcases d.signs i with b|b <;> simp [moment,a,b]

private lemma moment_weight (d : Frame) (R : ℝ) (x q : Space) (t : ℝ) :
    weight (d.π 3) t x (moment d q) = weight 3 t (flip (d.f x + ray R)) q := by
  have e : moment d q (d.π 3) = q 3 := by simp [moment]
  unfold weight
  rw [e]
  congr 4
  symm
  refine Finset.sum_equiv d.π (by simp) fun i hi => ?_
  have a := (Finset.mem_erase.mp hi).1
  simp [moment,a,flip,ray,axis,Frame.apply]
  ring


lemma cone (h : PointSpectral) (ha : RightAngles o G) (hc : EuclideanCone o G)
    {Γ : Finset Lift} (hg : IsSigns Γ) {ρ σ : Ix} (hs : ρ ≠ σ) {k : ℕ} {x : Fin k → Space}
    (u : Fin k → V) (hx : Generic x) {R : ℝ} (hr : Fits x R) :
    ConeFunction (wordPair o G Γ ρ σ x u) (chi ρ σ) R := by
  refine ⟨hr.1,chi_sign ρ σ,⟨3,?_⟩,chi_minus hs,?_⟩
  · unfold chi tau; split_ifs <;> norm_num
  intro i s es
  obtain ⟨d,rfl,ed⟩ := frame i (-s) (by rcases es with rfl|rfl <;> norm_num)
  obtain ⟨m,hm,hsupp,he⟩ := unordered h ha hc Γ _ (orbit_past o d hr hx hg u) (coef ρ σ)
  have hmom : Measurable (moment d) := by
    apply Continuous.measurable
    unfold moment
    apply (PiLp.continuous_toLp 2 (fun _ : Ix => ℝ)).comp
    apply continuous_pi; intro i; dsimp; fun_prop
  refine ⟨m.map (moment d),inferInstance,?_,fun p hp => ?_⟩
  · have mc : MeasurableSet (ConeAt (d.π 3)) :=
      (IsClosed.inter (isClosed_le (continuous_const (y := (0:ℝ)))
        (show Continuous (fun q : Space => q (d.π 3)) by fun_prop))
        (isClosed_le (show Continuous (fun q : Space => ∑ j ∈ Finset.univ.erase (d.π 3), q j ^ 2) by fun_prop)
          (show Continuous (fun q : Space => q (d.π 3) ^ 2) by fun_prop))).measurableSet
    rw [Measure.map_apply hmom mc.compl]
    exact measure_mono_null (fun q hq a => hq (moment_cone d a)) hsupp
  · let a := flip (d.f p + ray R)
    have ea : a 3 = s * p (d.π 3) - R := by simp [a,Frame.apply,ed]; ring
    have b : 0 ≤ a 3 := ea.symm ▸ sub_nonneg.mpr hp
    rw [← orbit_eq ha d hr hx hg u ρ σ b p (by simp [a]),he a b,ea,
      integral_map hmom.aemeasurable (Continuous.aestronglyMeasurable (by unfold weight; fun_prop))]
    exact integral_congr_ae (Eventually.of_forall fun q => (moment_weight d R p q _).symm)

end
end TargetReconstruction.Rotation.Split
