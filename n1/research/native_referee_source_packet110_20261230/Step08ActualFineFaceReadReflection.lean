import Step08ActualWilsonWeightReflection
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

/-- On SU(2), inverse equals the two-by-two adjugate exactly. -/
theorem su2_inv_adjugate_actual (g : SU2) : (g⁻¹).val=adjugate g.val := by
  have hd : det g.val=1 := (mem_specialUnitaryGroup_iff.mp g.property).2
  have h : g.val*adjugate g.val=1 := by rw [mul_adjugate,hd,one_smul]
  have hg : (g⁻¹).val*g.val=1 := congrArg Subtype.val (inv_mul_cancel g)
  calc
    _ = (g⁻¹).val*(g.val*adjugate g.val) := by rw [h,mul_one]
    _ = _ := by rw [← mul_assoc,hg,one_mul]

theorem su2_pauli_trace_inv_actual (g : SU2) (a : Fin 3) :
    trace (pauli a*(g⁻¹).val)= -trace (pauli a*g.val) := by
  rw [su2_inv_adjugate_actual,adjugate_fin_two]
  fin_cases a <;> simp [pauli,trace_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring

def su2FaceColor (a : Fin 3) (g : SU2) : ℂ :=
    trace (pauli a*g.val)/(2*I)

theorem su2FaceColor_inv (a : Fin 3) (g : SU2) :
    su2FaceColor a g⁻¹= -su2FaceColor a g := by
  unfold su2FaceColor
  rw [su2_pauli_trace_inv_actual,neg_div]

/-- Exactly the backward transported normal face stencil after reflection.
It is NOT the original forward face at the same odd-root site. -/
def reflectedStencilRead (μ ρ σ : Fin 4) (U : GaugeField (N*2))
    (x : Lattice N) (a : Fin 3) : ℂ :=
  if ρ=μ ∨ σ=μ then
    let y := fineSite x-unitStep μ
    let k := (U (y,μ))⁻¹
    su2FaceColor a (k*plaquette U y ρ σ*k⁻¹)
  else fieldStrength U x ρ σ a

theorem actual_fieldStrength_reflected_stencil (cut : Lattice N) (μ ρ σ : Fin 4)
    (h : ρ≠σ) (U : GaugeField (N*2)) (x : Lattice N) (a : Fin 3) :
    fieldStrength (doubledReflectGauge cut μ U) x ρ σ a =
      if ρ=μ ∨ σ=μ then -reflectedStencilRead μ ρ σ U (reflectSite cut μ x) a
      else reflectedStencilRead μ ρ σ U (reflectSite cut μ x) a := by
  have hy : doubledReflectSite cut μ (fineSite x+unitStep μ)=
      fineSite (reflectSite cut μ x)-unitStep μ := by
    rw [doubledReflectSite_step,if_pos rfl,doubledReflectSite_fineSite]
  by_cases hρ : ρ=μ
  · subst ρ
    rw [if_pos (Or.inl rfl)]
    unfold fieldStrength reflectedStencilRead
    rw [if_pos (Or.inl rfl)]
    rw [doubled_reflect_plaquette_first cut μ σ h,hy]
    let y := fineSite (reflectSite cut μ x)-unitStep μ
    let k := (U (y,μ))⁻¹
    have hh : su2FaceColor a (k*(plaquette U y μ σ)⁻¹*k⁻¹)=
        -su2FaceColor a (k*plaquette U y μ σ*k⁻¹) := by
      rw [← show (k*plaquette U y μ σ*k⁻¹)⁻¹=k*(plaquette U y μ σ)⁻¹*k⁻¹ by group]
      exact su2FaceColor_inv a _
    simpa only [k,inv_inv,y,su2FaceColor] using hh
  · by_cases hσ : σ=μ
    · subst σ
      rw [if_pos (Or.inr rfl)]
      unfold fieldStrength reflectedStencilRead
      rw [if_pos (Or.inr rfl)]
      rw [doubled_reflect_plaquette_second cut ρ μ h,hy]
      let y := fineSite (reflectSite cut μ x)-unitStep μ
      let k := (U (y,μ))⁻¹
      have hh : su2FaceColor a (k*(plaquette U y ρ μ)⁻¹*k⁻¹)=
          -su2FaceColor a (k*plaquette U y ρ μ*k⁻¹) := by
        rw [← show (k*plaquette U y ρ μ*k⁻¹)⁻¹=k*(plaquette U y ρ μ)⁻¹*k⁻¹ by group]
        exact su2FaceColor_inv a _
      simpa only [k,inv_inv,y,su2FaceColor] using hh
    · rw [if_neg (not_or.mpr ⟨hρ,hσ⟩)]
      unfold reflectedStencilRead fieldStrength
      rw [if_neg (not_or.mpr ⟨hρ,hσ⟩),doubled_reflect_plaquette_tangent cut μ ρ σ hρ hσ,
        doubledReflectSite_fineSite]

#print axioms su2_pauli_trace_inv_actual
#print axioms actual_fieldStrength_reflected_stencil
end
end Paper
