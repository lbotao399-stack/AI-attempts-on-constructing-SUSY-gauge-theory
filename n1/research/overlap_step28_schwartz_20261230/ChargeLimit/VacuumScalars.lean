import ChargeLimit.BoostRigidity
import ChargeLimit.ShearRegular
import ChargeLimit.MomentKernelChoice

/-! No multiplicity, domain inclusion, differentiability of spin
or boundedness of vacuum compressions is needed to prove scalar action
on the translation-invariant subspace. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Wedge
open Physical Frames Ordered
variable {T : QuantumTheory} (W : SectorBase T)

lemma diagonal_fixed (hs : SpectrumCondition T) (x : Vacua.Fixed W)
    {s : ℝ} (hp : 0 < s) :
    T.poincare 0 (Vacua.boost s (Complex.ofReal_ne_zero.mpr hp.ne')) x = x := by
  have he := boost_fixed W x hs (2*Real.log s)
  have hb : boost (2*Real.log s) =
      Vacua.boost s (Complex.ofReal_ne_zero.mpr hp.ne') := by
    apply Subtype.ext
    simp [boost,Vacua.boost,Real.exp_log hp]
  rwa [hb] at he

theorem shear_fixed (hs : SpectrumCondition T) (x : Vacua.Fixed W) :
    T.poincare 0 (Pauli.shear 1) x = x := by
  let A (n : ℕ) := Pauli.shear ((node n:ℂ)^2*1)
  have ha : Tendsto A atTop (𝓝 1) := by
    have hh : Tendsto (fun n => (node n:ℂ)^2*1) atTop (𝓝 0) := by
      simpa using (nodes_tend.pow (2:ℕ)).mul_const 1
    have he := (Vacua.shear_cont.tendsto _).comp hh
    rwa [Vacua.shear_zero] at he
  have hv : Tendsto (fun n => T.poincare 0 (A n) x) atTop (𝓝 (x:T.H)) := by
    have he := ((W.poincare_continuous (x:T.H)).tendsto (0,1)).comp
      ((tendsto_const_nhds (x:=(0:X))).prodMk_nhds ha)
    rw [W.poincare_one] at he
    exact he
  let y : Vacua.Fixed W := ⟨_,Vacua.spin_fixed W (Pauli.shear 1) x⟩
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hv
    (Eventually.of_forall fun n => ?_)
  have he := (diagonal_fixed W hs y (node_pos n)).symm
  change T.poincare 0 (Pauli.shear 1) x =
    T.poincare 0 _ (T.poincare 0 (Pauli.shear 1) x) at he
  rw [← Vacua.spin_mul W,Vacua.contract_shear,Vacua.spin_mul W,diagonal_fixed W hs x (node_pos n)] at he
  exact he

theorem scalars (hs : SpectrumCondition T) : Vacua.Scalars W :=
  (Vacua.scalars_iff W).mpr (Vacua.test_of_fixed W (shear_fixed W hs))

theorem regular (hs : SpectrumCondition T) : Vacua.RegularShear W :=
  (Vacua.regular_iff W).mpr (scalars W hs)

end ChargeLimit.Wedge
namespace ChargeLimit.GNS
open Physical Ordered

theorem SpectralMoments.shear {m : Word → ℂ} (h : SpectralMoments m) : ShearTest m := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert h.fields.positive
  let W := R.prior h.invariant Z h.fields
  have he : vacuumNumber (kinBase W) = m := funext fun w => R.moment h.invariant Z _ w
  have hs := Realization.spectrum W (R.canonical h.invariant Z h.fields) (he.symm ▸ h.energy)
  exact he ▸ (Vacua.scalars_iff W).mp (Wedge.scalars W hs)

end ChargeLimit.GNS
