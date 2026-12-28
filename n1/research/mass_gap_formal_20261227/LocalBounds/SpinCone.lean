import LocalBounds.SpinAction

/-!
# A transitive action on the punctured future cone

The north chart uses a positive real first entry of the first column.
The second chart covers the opposite generator, so no null direction is
excluded. The base point is the covector with components (1,0,0,1).
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

abbrev Compose.Light := ↥Spectral.nullPart

def Compose.north : D2.V := ![1,0,0,1]

theorem Compose.pauli_north : pauli north = !![(2 : ℂ),0;0,0] := by
  have h2 : north 2 = 0 := rfl
  have h3 : north 3 = 1 := rfl
  have h0 : north 0 = 1 := rfl
  have h1 : north 1 = 0 := rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pauli,h0,h1,h2,h3]

theorem Compose.north_null : Spectral.split north ∈ nullPart := by
  constructor
  · intro h
    have e : (1 : ℝ) = 0 := congrArg Prod.fst h
    exact one_ne_zero e
  · have h := split_spatial_sq north
    change ‖(Spectral.split north).2‖ ^ 2 = (0:ℝ)^2 + 0^2 + 1^2 at h
    norm_num at h
    change ‖(Spectral.split north).2‖ = 1
    exact h.resolve_right (by linarith [norm_nonneg (Spectral.split north).2])

def Compose.pole : Light := ⟨Spectral.split north,north_null⟩

theorem Compose.spin_column (g : SL2) :
    dualAction (spinTest g) pole.val =
      Spectral.split ![Complex.normSq ((g : Mat2) 0 0) + Complex.normSq ((g : Mat2) 1 0),
        2 * ((g : Mat2) 1 0 * conj ((g : Mat2) 0 0)).re,
        2 * ((g : Mat2) 1 0 * conj ((g : Mat2) 0 0)).im,
        Complex.normSq ((g : Mat2) 0 0) - Complex.normSq ((g : Mat2) 1 0)] := by
  change dualAction (spinTest g) (Spectral.split north) = _
  rw [spin_dual_split,pauli_north]
  apply congrArg Spectral.split
  funext i
  fin_cases i <;>
    simp [cartesian,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
      Complex.star_def,Complex.normSq_apply] <;> ring

theorem Compose.spin_pole_null (h : SL2) : dualAction (spinTest h) pole.val ∈ nullPart := by
  constructor
  · have hz : dualAction (spinTest h) 0 = 0 := by
      apply freq_injective
      apply LinearMap.ext
      intro v
      rw [dual_action_value]
      simp [nullFreq]
    exact fun eq => pole.property.1 (dual_action_injective _ (eq.trans hz.symm))
  · have hm := spin_mass h pole.val
    rw [pole.property.2,sub_self] at hm
    have ht : 0 ≤ (dualAction (spinTest h) pole.val).1 := by
      rw [spin_column]
      exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    nlinarith [norm_nonneg (dualAction (spinTest h) pole.val).2]

theorem Compose.spin_column_exists (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ g : SL2, (g : Mat2) 0 0 = a ∧ (g : Mat2) 1 0 = b := by
  rcases h with ha|hb
  · exact ⟨⟨!![a,0;b,a⁻¹],by simp [Matrix.det_fin_two,ha]⟩,rfl,rfl⟩
  · exact ⟨⟨!![a,-b⁻¹;b,0],by simp [Matrix.det_fin_two,hb]⟩,rfl,rfl⟩

theorem Compose.null_time_pos {z : Four} (h : z ∈ nullPart) : 0 < z.1 := by
  rw [← h.2]
  apply norm_pos_iff.mpr
  intro e
  apply h.1
  exact Prod.ext (by rw [← h.2,e,norm_zero]; rfl) e

theorem Compose.spin_north_chart (x : D2.V)
    (h : x 0 ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
    (hpos : 0 < x 0 + x 3) :
    ∃ g : SL2, dualAction (spinTest g) pole.val = Spectral.split x := by
  let t := Real.sqrt ((x 0 + x 3) / 2)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have sqt : t ^ 2 = (x 0 + x 3) / 2 := Real.sq_sqrt (by linarith)
  let b : ℂ := ⟨x 1 / (2*t), x 2 / (2*t)⟩
  obtain ⟨g,e₁,e₂⟩ := spin_column_exists (t : ℂ) b
    (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  have sqa : Complex.normSq (t : ℂ) = (x 0 + x 3)/2 := by
    simpa [Complex.normSq_apply,sq] using sqt
  have sqb : Complex.normSq b = (x 0 - x 3)/2 := by
    have eq : x 1 ^ 2 + x 2 ^ 2 = (x 0 - x 3) * (2 * t ^ 2) := by
      rw [sqt]
      nlinarith
    simp only [Complex.normSq_apply,b]
    field_simp
    nlinarith
  refine ⟨g,?_⟩
  rw [spin_column,e₁,e₂,sqa,sqb]
  apply congrArg Spectral.split
  funext i
  fin_cases i <;> simp [b] <;> field_simp <;> ring

theorem Compose.spin_south_chart (x : D2.V)
    (h : x 0 ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
    (hp : 0 < x 0) (hzero : x 0 + x 3 ≤ 0) :
    ∃ g : SL2, dualAction (spinTest g) pole.val = Spectral.split x := by
  have hw : x 0 + x 3 = 0 := by
    nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
  have hx : x 1 = 0 := by nlinarith [sq_nonneg (x 2)]
  have hy : x 2 = 0 := by nlinarith
  let t := Real.sqrt (x 0)
  have ht : 0 < t := Real.sqrt_pos.mpr hp
  obtain ⟨g,e₁,e₂⟩ := spin_column_exists 0 (t : ℂ)
    (Or.inr (Complex.ofReal_ne_zero.mpr ht.ne'))
  have sqb : Complex.normSq (t : ℂ) = x 0 := by
    simpa [Complex.normSq_apply,sq,t] using Real.sq_sqrt hp.le
  refine ⟨g,?_⟩
  rw [spin_column,e₁,e₂,sqb]
  apply congrArg Spectral.split
  funext i
  fin_cases i <;> simp [hx,hy]
  linarith


theorem Compose.spin_orbit (p : Light) : ∃ g : SL2, dualAction (spinTest g) pole.val = p.val := by
  let x := merge p.val
  have hx : Spectral.split x = p.val := split_four p.val
  have h0 : x 0 = p.val.1 := (split_merge p.val).1
  have h : x 0 ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [← split_spatial_sq,hx,p.property.2,h0]
  rw [← hx]
  rcases lt_or_ge 0 (x 0 + x 3) with hn|hs
  · exact spin_north_chart x h hn
  · exact spin_south_chart x h (h0.symm ▸ null_time_pos p.property) hs

theorem Compose.spin_closure (g : SL2) (p : Light) :
    dualAction (spinTest g) p.val ∈ nullPart := by
  obtain ⟨h,eh⟩ := spin_orbit p
  rw [← eh,← spin_dual_mul]
  exact spin_pole_null _

def Compose.spinAct : MulAction SL2 Light where
  smul g p := ⟨dualAction (spinTest g) p.val,spin_closure g p⟩
  one_smul p := Subtype.ext (spin_dual_one p.val)
  mul_smul g h p := Subtype.ext (spin_dual_mul g h p.val)

attribute [local instance] spinAct

theorem Compose.light_embedding : MeasurableEmbedding (fun p : Light => p.val) :=
  MeasurableEmbedding.subtype_coe meas_null

theorem Compose.spin_measurable_action : MeasurableSMul₂ SL2 Light := by
  constructor
  apply light_embedding.measurable_comp_iff.mp
  exact continuous_spin_dual.measurable.comp
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))

theorem Compose.spin_transitive (p : Light) : ∃ h : SL2, h • pole = p := by
  obtain ⟨g,eg⟩ := spin_orbit p
  exact ⟨g,Subtype.ext eg⟩

theorem Compose.spin_dual (h : SL2) (p : Light) (x : D2.V) :
    nullFreq (h • p).val x = nullFreq p.val (spinTest h x) :=
  dual_action_value _ _ _

#print axioms XuGap.Compose.pauli_north
#print axioms XuGap.Compose.north_null
#print axioms XuGap.Compose.spin_column
#print axioms XuGap.Compose.spin_pole_null
#print axioms XuGap.Compose.spin_column_exists
#print axioms XuGap.Compose.null_time_pos
#print axioms XuGap.Compose.spin_north_chart
#print axioms XuGap.Compose.spin_south_chart
#print axioms XuGap.Compose.spin_orbit
#print axioms XuGap.Compose.spin_closure
#print axioms XuGap.Compose.light_embedding
#print axioms XuGap.Compose.spin_measurable_action
#print axioms XuGap.Compose.spin_transitive
#print axioms XuGap.Compose.spin_dual
end XuGap
