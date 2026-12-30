import VacuumTests.Panel
import VacuumTests.Chart

/-! The error is tested on the unbuffered vacuum with a single real compact profile. At each radius the coefficients may be fitted anew. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

open NativeSchwartz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

def difference (i : ι) (v : V) : ι →₀ ℂ :=
  Finsupp.single (C.label false v) 1 + Finsupp.single (C.label true v) 1 -
    Finsupp.single i 1

theorem difference_state (i : ι) (v : V) :
    state Z (difference C i v) = chartState C v - column Z i := by
  simp only [difference,state,map_sub,map_add,Finsupp.linearCombination_single,one_smul]
  rfl

def residual (i : ι) (n : ℕ) (v : V) : J.resolution.smooth :=
  smear Z (localSample 0 n) (difference C i v) Z.fields.vacuum

theorem residual_value (i : ι) (n : ℕ) (v : V) :
    residual C i n v =
      (C.readTest false (localSample 0 n) v + C.readTest true (localSample 0 n) v -
        (Z.fields.smear i (localSample 0 n)).act) Z.fields.vacuum := by
  have h (p : Bool) : C.readTest p (localSample 0 n) v =
      (Z.fields.smear (C.label p v) (localSample 0 n)).act :=
    C.sample _ (localSample_compact 0 n) p v
  rw [h,h]
  simp only [residual,difference,smear,map_sub,map_add,Finsupp.linearCombination_single,one_smul]

omit [CompleteSpace H] in
theorem buffer_contract (J : JointSpectrum H) (x : H) : ‖J.buffer x‖ ≤ ‖x‖ := by
  have h : ‖J.buffer‖ ≤ 1 := J.cost bufferSymbol_bounded 1 fun p => by
    rw [bufferSymbol_norm,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (le_max_right _ _)
  exact (J.buffer.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) h)

theorem residual_bound (i : ι) (M : Submodule ℂ V) [FiniteDimensional ℂ M] :
    ∀ᶠ n in atTop, ∀ v ∈ M,
      ‖chartState C v - column Z i‖ ≤ 2 * ‖residual C i n v‖ := by
  let E : Submodule ℂ H := M.map (chartState C) ⊔ Submodule.span ℂ {column Z i}
  haveI : FiniteDimensional ℂ E := by unfold E; infer_instance
  filter_upwards [panel_error Z E (show 0 < (1/2:ℝ) by norm_num)] with n hn
  intro v hv
  have he : state Z (difference C i v) ∈ E := by
    rw [difference_state]
    exact E.sub_mem (Submodule.mem_sup_left ⟨v,hv,rfl⟩)
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  have hw := hn _ he
  rw [difference_state] at hw
  have hx : ‖measured Z (localSample 0 n) (difference C i v)‖ ≤ ‖residual C i n v‖ :=
    buffer_contract J _
  linarith [norm_sub_norm_le (chartState C v - column Z i)
    (measured Z (localSample 0 n) (difference C i v)),
    norm_sub_rev (chartState C v - column Z i) (measured Z (localSample 0 n) (difference C i v))]

#print axioms XuGap.VacuumTests.difference
#print axioms XuGap.VacuumTests.difference_state
#print axioms XuGap.VacuumTests.residual
#print axioms XuGap.VacuumTests.residual_value
#print axioms XuGap.VacuumTests.buffer_contract
#print axioms XuGap.VacuumTests.residual_bound

end XuGap.VacuumTests
