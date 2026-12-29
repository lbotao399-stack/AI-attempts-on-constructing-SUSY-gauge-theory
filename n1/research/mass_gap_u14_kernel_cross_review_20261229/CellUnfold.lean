import Mathlib

/-! # Integrals of lattice periodic functions over translated unit cells -/
noncomputable section
namespace XuGap.MagneticKernel
open MeasureTheory Set Submodule

abbrev Lattice := span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))

instance : MeasurableVAdd Lattice (Fin 4 → ℝ) where
  measurable_const_vadd l := measurable_const_add (l:Fin 4 → ℝ)
  measurable_vadd_const x := measurable_subtype_coe.add_const x

instance : VAddInvariantMeasure Lattice (Fin 4 → ℝ) volume :=
  ⟨fun l s _ => measure_preimage_add volume (l:Fin 4 → ℝ) s⟩

/-- The closed-open cube of side one centred at `y`. -/
def centred (y : Fin 4 → ℝ) : Set (Fin 4 → ℝ) := {x | ∀ i, y i-1/2 ≤ x i ∧ x i < y i+1/2}

theorem unit_domain : IsAddFundamentalDomain Lattice
    (univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1) (volume : Measure (Fin 4 → ℝ)) := by
  have h := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin 4)) volume
  rwa [ZSpan.fundamentalDomain_pi_basisFun] at h

theorem centred_domain (y : Fin 4 → ℝ) :
    IsAddFundamentalDomain Lattice (centred y) (volume : Measure (Fin 4 → ℝ)) := by
  haveI : VAddCommClass (Fin 4 → ℝ) Lattice (Fin 4 → ℝ) :=
    ⟨fun a l x => by
      change a + ((l:Fin 4 → ℝ) + x) = (l:Fin 4 → ℝ) + (a+x)
      abel⟩
  have h := unit_domain.vadd_of_comm (fun i => y i-1/2 : Fin 4 → ℝ)
  convert h using 1
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  simp only [centred,mem_setOf_eq,mem_univ_pi,mem_Ico,vadd_eq_add,Pi.add_apply,Pi.neg_apply]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem lattice_invariant {β : Type*} {f : (Fin 4 → ℝ) → β}
    (h : ∀ x i, f (x+Pi.single i 1) = f x) (l : Lattice) (x : Fin 4 → ℝ) : f (l +ᵥ x) = f x := by
  obtain ⟨v,hv⟩ := l
  change f (v+x) = f x
  let S : AddSubgroup (Fin 4 → ℝ) :=
    { carrier := {v | ∀ x, f (v+x) = f x}
      zero_mem' := fun x => by rw [zero_add]
      add_mem' := fun {a b} ha hb x => by rw [add_assoc,ha,hb]
      neg_mem' := fun {a} ha x => by
        have := ha (-a+x)
        rw [add_neg_cancel_left] at this
        exact this.symm }
  have s : span ℤ (Set.range (Pi.basisFun ℝ (Fin 4))) ≤ AddSubgroup.toIntSubmodule S := by
    rw [span_le]
    rintro _ ⟨i,rfl⟩ x
    rw [Pi.basisFun_apply,add_comm]
    exact h x i
  exact s hv x

theorem cell_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin 4 → ℝ) → V} (h : ∀ x i, f (x+Pi.single i 1) = f x) (y : Fin 4 → ℝ) :
    ∫ x in centred y, f x = ∫ x in univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1, f x :=
  (centred_domain y).setIntegral_eq unit_domain (lattice_invariant h)

theorem centred_nhds (y : Fin 4 → ℝ) : centred y ∈ nhds y := by
  refine Filter.mem_of_superset (Metric.ball_mem_nhds y (by norm_num : (0:ℝ) < 1/2)) ?_
  intro x hx i
  have a := (abs_lt.mp ((norm_le_pi_norm (x-y) i).trans_lt (mem_ball_iff_norm.mp hx)))
  simp only [Pi.sub_apply] at a
  constructor <;> linarith [a.1,a.2]

theorem cell_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin 4 → ℝ) → V} (m : AEStronglyMeasurable f volume)
    (h : ∀ x i, ‖f (x+Pi.single i 1)‖ = ‖f x‖)
    (k : IntegrableOn f (univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1)) :
    LocallyIntegrable f volume := by
  intro y
  refine ⟨centred y,centred_nhds y,?_⟩
  have a := ((centred_domain y).integrableOn_iff unit_domain
    (f:=fun x => ‖f x‖) (lattice_invariant (f:=fun x => ‖f x‖) h)).mpr k.norm
  exact (integrable_norm_iff m.restrict).mp a

end XuGap.MagneticKernel
end
#print axioms XuGap.MagneticKernel.cell_integral
#print axioms XuGap.MagneticKernel.cell_integrable
