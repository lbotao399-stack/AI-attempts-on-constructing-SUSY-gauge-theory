import TargetLocalPairMass.Axis

/-! Exact multiplication by one affine factor when a single pair receives more mass. -/

namespace TargetLocalPairMass
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
theorem zero_mass : slotMass (N := N) 0 = 0 := by
  simp [slotMass]

theorem add_mass (h k : Slot N → ℝ) :
    slotMass (h+k) = slotMass h + slotMass k := by
  ext i j
  by_cases e : i = j <;> simp [slotMass,e]

theorem nil_exp {x : Grassmann N} (hx : x * x = 0) : grassExp x = 1 + x := by
  unfold grassExp
  have a := Fintype.card_pos (α := Component N)
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [ek,Finset.sum_range_succ',Finset.sum_range_succ']
  have w (i : ℕ) : x ^ (i+1+1) = 0 := by
    rw [pow_succ,pow_succ,mul_assoc,hx,mul_zero]
  simp only [w,smul_zero,Finset.sum_const_zero,zero_add]
  simp [add_comm]

theorem axis_form (q : Slot N) (t : ℝ) :
    form (onSpin chargeConj * slotMass (Pi.single q t)) = (t : ℂ) • letter q := by
  rw [expand]
  simp [Pi.single_apply,ite_smul]

theorem affine (D : FieldOp N) (h : Slot N → ℝ) (q : Slot N) (t : ℝ) :
    gaussian (onSpin chargeConj * (D + slotMass (h + Pi.single q t))) =
      gaussian (onSpin chargeConj * (D + slotMass h)) * (1 + (t : ℂ) • letter q) := by
  rw [add_mass, ← add_assoc, mul_add]
  change grassExp (form (_ + _)) = grassExp (form _) * _
  rw [form_add,Paper.exp_add (form_even _) (form_even _) (form_body _) (form_body _),
    axis_form, nil_exp (x := (t : ℂ) • letter q)]
  rw [smul_mul_assoc, mul_smul_comm, letter_nil, smul_zero, smul_zero]

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.zero_mass
#print axioms TargetLocalPairMass.add_mass
#print axioms TargetLocalPairMass.nil_exp
#print axioms TargetLocalPairMass.axis_form
#print axioms TargetLocalPairMass.affine
