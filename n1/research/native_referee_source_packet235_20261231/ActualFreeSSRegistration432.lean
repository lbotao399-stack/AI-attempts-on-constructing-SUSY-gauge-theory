import ActualFreeSSOneLetter432

/-! Registration of actual nested SS row into the common free
seven-row reference. The remaining local analytic input is the
physical one-letter radial flux supplier, stated here as its
literal fixed-exterior-point four-word consequence (not a
fitted integrated free value). -/
namespace ChargeCalibration
open GoT LatticeGap LatticeDag.FieldNodes MeasureTheory Set
open LinearJets.RadialGaussian
open scoped BigOperators ContDiff Matrix
noncomputable section

def pairBlockEquiv : (Fin 4→E4) ≃ᵐ ((Fin 2→E4)×(Fin 2→E4)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2⊕Fin 2=>E4)
    (finSumFinEquiv (m:=2) (n:=2)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2⊕Fin 2=>E4))

theorem pairBlock_measPreserving : MeasurePreserving pairBlockEquiv volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2⊕Fin 2=>E4)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 2⊕Fin 2=>E4)
      (finSumFinEquiv (m:=2) (n:=2)).symm)

theorem pairBlock_inverse (zw xy : Fin 2→E4) :
    pairBlockEquiv.symm (zw,xy)=![zw 0,zw 1,xy 0,xy 1] := by
  funext i
  fin_cases i <;> rfl

/-- Exact ordered first and second current raw Gaussian kernel.
No swap of the two odd factors in this definition. -/
def nestedSSpoint (ν μ : Fin 4) (zw xy : Fin 2→E4) : ℂ :=
  pointRaw (![zw 0,zw 1,xy 0,xy 1])
    (![rawS ν 3,rawS μ 0,rawB 0 1,rawB 2 3])

def innerOuterRead (F : ActualFreeCalibration) (ν μ : Fin 4)
    (second : Bool) (xy : Fin 2→E4) : ℂ :=
  ∫ zw : Fin 2→E4,
    profile [ν] (if second then F.base.f2 else F.base.f1) (zw 0)*
    profile [μ] F.base.f (zw 1)*nestedSSpoint ν μ zw xy

def actualLocalSS (F : ActualFreeCalibration) (xy : Fin 2→E4) : ℂ :=
  ∑ ν : Fin 4,∑ μ : Fin 4,
    (innerOuterRead F ν μ false xy-innerOuterRead F ν μ true xy)

/-- This is the exact local radial flux obligation, not the
integrated SS comparison. For each fixed exterior pair it uses
original one-letter fluxes on B1; f2's barqB1 vanishes and f1
produces the literal doubleB1Raw at the active point. -/
structure LiteralLocalSS (F : ActualFreeCalibration) : Prop where
  outer : ∀ xy : Fin 2→E4,xy 0∈tsupport F.pair.g→xy 1∈tsupport F.pair.gp →
    (∑ ν : Fin 4,∑ μ : Fin 4,innerOuterRead F ν μ false xy) =
      pointRaw (![xy 0,xy 1]) (![doubleB1Raw,rawB 2 3])
  inner : ∀ xy : Fin 2→E4,xy 0∈tsupport F.pair.g→xy 1∈tsupport F.pair.gp →
    (∑ ν : Fin 4,∑ μ : Fin 4,innerOuterRead F ν μ true xy)=0

theorem actualLocalSS_eq (F : ActualFreeCalibration) (H : LiteralLocalSS F)
    (xy : Fin 2→E4) (hx : xy 0∈tsupport F.pair.g) (hy : xy 1∈tsupport F.pair.gp) :
    actualLocalSS F xy=oldB12DoubleFlux (oldCoords (xy 0-xy 1)) := by
  unfold actualLocalSS
  simp only [Finset.sum_sub_distrib]
  rw [H.outer xy hx hy,H.inner xy hx hy,sub_zero]
  have h : xy 0≠xy 1 := fun he=>Set.disjoint_left.mp (actual_free_pair_sep F) hx (he.symm ▸hy)
  exact actual_doubleB1_B2_point _ _ h

/-- A single nested literal free word can be integrated with the
two current coordinates first and then the two scalar coordinates.
All derivatives are on prescribed profiles before this change of
integration order. -/
theorem nestedSS_word_read (F : ActualFreeCalibration) (ν μ : Fin 4) (second : Bool) :
    freeWordRead (F.base.read 1) (nestedWord .S .S ν μ second) =
      ∫ xy : Fin 2→E4,F.pair.g (xy 0)*F.pair.gp (xy 1)*innerOuterRead F ν μ second xy := by
  let K := freeWordIntegrand (F.base.read 1) (nestedWord .S .S ν μ second)
  have hs : (nestedWord .S .S ν μ second).Pairwise (fun s t=>
      Disjoint (tsupport (F.base.read 1 s.profile)) (tsupport (F.base.read 1 t.profile))) := by
    obtain ⟨r,j,h⟩ := nested_in_roster .S .S ν μ second
    exact h ▸ F.separated r j
  have hi := freeWord_integrable _ _ F.compact hs
  have he := pairBlock_measPreserving.symm.integrable_comp_emb
    pairBlockEquiv.symm.measurableEmbedding |>.mpr hi
  unfold freeWordRead
  rw [←pairBlock_measPreserving.symm.integral_comp',integral_prod_symm _ he]
  apply integral_congr_ae
  filter_upwards [] with xy
  unfold innerOuterRead
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with zw
  rw [pairBlock_inverse]
  unfold freeWordIntegrand freeWordPoint nestedSSpoint
  simp only [nestedWord,Fin.prod_univ_four,CalibrationSlot.label,CalibrationTag.raw,rawCurrent,
    ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,F.pair_g,F.pair_gp]
  cases second <;> simp <;> ring

end
end ChargeCalibration

#print axioms ChargeCalibration.pairBlock_measPreserving
#print axioms ChargeCalibration.actualLocalSS_eq
#print axioms ChargeCalibration.nestedSS_word_read

namespace ChargeCalibration
open GoT LatticeGap LatticeDag.FieldNodes MeasureTheory Set LinearJets.RadialGaussian
open scoped BigOperators ContDiff Matrix
noncomputable section

theorem nestedSS_word_integrable (F : ActualFreeCalibration) (ν μ : Fin 4) (second : Bool) :
    Integrable (fun xy : Fin 2→E4 =>
      F.pair.g (xy 0)*F.pair.gp (xy 1)*innerOuterRead F ν μ second xy) := by
  let K := freeWordIntegrand (F.base.read 1) (nestedWord .S .S ν μ second)
  have hs : (nestedWord .S .S ν μ second).Pairwise (fun s t=>
      Disjoint (tsupport (F.base.read 1 s.profile)) (tsupport (F.base.read 1 t.profile))) := by
    obtain ⟨r,j,h⟩ := nested_in_roster .S .S ν μ second
    exact h ▸ F.separated r j
  have hi := freeWord_integrable _ _ F.compact hs
  have he := pairBlock_measPreserving.symm.integrable_comp_emb
    pairBlockEquiv.symm.measurableEmbedding |>.mpr hi
  have hInt := he.integral_prod_left
  apply hInt.congr
  filter_upwards [] with xy
  unfold innerOuterRead
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with zw
  rw [pairBlock_inverse]
  unfold freeWordIntegrand freeWordPoint nestedSSpoint
  simp only [nestedWord,Fin.prod_univ_four,CalibrationSlot.label,CalibrationTag.raw,rawCurrent,
    ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,F.pair_g,F.pair_gp]
  cases second <;> simp <;> ring

theorem nestedSS_integral (F : ActualFreeCalibration) :
    F.readings.SS=∫ xy:Fin 2→E4,
      F.pair.g (xy 0)*F.pair.gp (xy 1)*actualLocalSS F xy := by
  change yNested (freeWordRead (F.base.read 1)) .S .S=_
  unfold yNested actualLocalSS
  simp_rw [nestedSS_word_read,mul_sub,Finset.mul_sum]
  simp_rw [integral_sub (nestedSS_word_integrable F _ _ false)
    (nestedSS_word_integrable F _ _ true)]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro ν _
    rw [integral_finset_sum]
    intro μ _
    exact (nestedSS_word_integrable F ν μ false).sub
      (nestedSS_word_integrable F ν μ true)
  · intro ν _
    exact integrable_finset_sum _ fun μ _=>(nestedSS_word_integrable F ν μ false).sub
      (nestedSS_word_integrable F ν μ true)

theorem oldB12_kernel_physical (x : E4) :
    oldB12kernel (oldCoords x)=physicalPairKernel x := by
  have h := old_bilinear_pair x 0
  rw [old_pair_color_sum] at h
  simpa [oldB12kernel,physicalPairKernel,oldCoords] using h

theorem oldB12_kernel_smooth : ContDiffOn ℝ ∞ oldB12kernel nz := by
  unfold oldB12kernel
  exact contDiffOn_const.mul (((spinor_smooth 0 2).mul (spinor_smooth 1 3)).neg.add
    ((spinor_smooth 0 3).mul (spinor_smooth 1 2)))

theorem B12_physical_derivative (x : E4) (hx : x≠0) (μ : Fin 4) :
    partial μ oldB12kernel (oldCoords x)=
      deriv (fun t=>physicalPairKernel (line x (μ+1) t)) 0 := by
  have ho : oldCoords x≠0 := fun e=>hx (oldCoords_injective (by simpa using e))
  rw [partial_eq_oldLine (oldCoords x) μ
      ((oldB12_kernel_smooth.contDiffAt (nz_open.mem_nhds ho)).differentiableAt (by simp))]
  simp_rw [←oldCoords_line,oldB12_kernel_physical]

def physicalDoubleFlux (x : E4) : ℂ := oldB12DoubleFlux (oldCoords x)

theorem physicalDoubleFlux_eq (x : E4) (hx : x≠0) :
    physicalDoubleFlux x=16*∑ ν : Fin 4,literalT ν 0 1*
      deriv (fun t=>physicalPairKernel (line x ν t)) 0 := by
  have ho : oldCoords x≠0 := fun e=>hx (oldCoords_injective (by simpa using e))
  unfold physicalDoubleFlux
  rw [oldB12_doubleFlux_derivative _ ho]
  simp_rw [B12_physical_derivative x hx]
  rw [←Equiv.sum_comp (Equiv.addRight (1:Fin 4))]
  apply congrArg (fun z:ℂ=>16*z)
  apply Finset.sum_congr rfl
  intro μ _
  simp [oldT,literalT,plusSpin,minusSpin]

theorem physicalDoubleFlux_smooth :
    ContDiffOn ℝ ∞ physicalDoubleFlux {x:E4|x≠0} := by
  -- explicit rational numerator/denominator for spinorFirst,
  -- spinorKernel and the finite actual coefficient array
  unfold physicalDoubleFlux oldB12DoubleFlux plusDoubleFluxColumn
  apply contDiffOn_const.mul
  have h (μ a b : Fin 4) :
      ContDiffOn ℝ ∞ (fun x=>spinorFirst (oldCoords x) μ a b) {x:E4|x≠0} := by
    apply (partial_smooth μ (spinor_smooth a b)).comp oldCoords_smooth.contDiffOn |>.congr
    · intro x hx
      have ho : oldCoords x≠0 := fun e=>hx (oldCoords_injective (by simpa using e))
      exact (spinor_first _ (normSq_pos _ ho).ne' _ _ _).symm
    · intro x hx
      exact fun e=>hx (oldCoords_injective (by simpa using e))
  have k (a b : Fin 4) :
      ContDiffOn ℝ ∞ (fun x=>spinorKernel a b (oldCoords x)) {x:E4|x≠0} :=
    (spinor_smooth a b).comp oldCoords_smooth.contDiffOn
      (fun x hx=>fun e=>hx (oldCoords_injective (by simpa using e)))
  exact (((((contDiffOn_sum fun μ _=>contDiffOn_sum fun p _=>contDiffOn_sum fun a _=>
    contDiffOn_const.mul (h μ a 2)).neg.mul (k 1 3)).sub
    ((k 0 2).mul (contDiffOn_sum fun μ _=>contDiffOn_sum fun p _=>contDiffOn_sum fun a _=>
      contDiffOn_const.mul (h μ a 3)))).add
    ((contDiffOn_sum fun μ _=>contDiffOn_sum fun p _=>contDiffOn_sum fun a _=>
      contDiffOn_const.mul (h μ a 3)).mul (k 1 2))).add
    ((k 0 3).mul (contDiffOn_sum fun μ _=>contDiffOn_sum fun p _=>contDiffOn_sum fun a _=>
      contDiffOn_const.mul (h μ a 2))))

/-- All actual four-slot free integrals now give the collaborator
SS lead if the literal local physical residue is supplied.
The only field of LiteralLocalSS is a fixed-point local flux
identity, not an arbitrary integrated free value. -/
theorem actual_free_SS (F : ActualFreeCalibration) (H : LiteralLocalSS F) :
    F.readings.SS=F.reference.lead := by
  rw [nestedSS_integral]
  have hD : Integrable physicalDoubleFlux F.pair.separation.law :=
    off_origin F.pair.separation physicalDoubleFlux_smooth.continuousOn
  have hm : Measurable physicalDoubleFlux := by
    unfold physicalDoubleFlux oldB12DoubleFlux plusDoubleFluxColumn spinorFirst spinorKernel
    fun_prop
  have hi := separated_difference_integrable F.pair.g F.pair.gp F.pair.compact.1 F.pair.compact.2
    (actual_free_pair_sep F) physicalDoubleFlux physicalDoubleFlux_smooth.continuousOn
  calc
    _ = ∫ xy : Fin 2→E4,F.pair.g (xy 0)*F.pair.gp (xy 1)*physicalDoubleFlux (xy 0-xy 1) := by
      apply integral_congr_ae
      filter_upwards [] with xy
      by_cases hx : xy 0∈tsupport F.pair.g
      · by_cases hy : xy 1∈tsupport F.pair.gp
        · rw [actualLocalSS_eq F H xy hx hy]
          rfl
        · have hz : F.pair.gp (xy 1)=0 := by
            by_contra hne; exact hy (subset_closure hne)
          simp [hz]
      · have hz : F.pair.g (xy 0)=0 := by
          by_contra hne; exact hx (subset_closure hne)
        simp [hz]
    _ = ∫ z,physicalDoubleFlux z ∂F.pair.separation.law := by
      rw [differenceLaw_integral F.pair physicalDoubleFlux hm hD]
      rw [←(volume_preserving_finTwoArrow E4).integral_comp',integral_prod _ hi]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      have hg : F.pair.g x=(F.pair.g x).re := by apply Complex.ext <;> simp [F.pair.real_g]
      have hp : F.pair.gp y=(F.pair.gp y).re := by apply Complex.ext <;> simp [F.pair.real_gp]
      simp only [MeasurableEquiv.finTwoArrow_apply,Complex.real_smul,hg,hp,mul_assoc]
    _ = 16*testZ F.pair.separation (1/Real.pi^2) := by
      unfold testZ
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [F.pair.separation.bounds] with x hx
      exact physicalDoubleFlux_eq x (point_ne F.pair.separation.hg hx.1)
    _ = F.reference.lead := by
      unfold ActualFreeCalibration.reference Free.lead
      rw [physical_constant]
      rfl

theorem actual_all_four_free_rows (F : ActualFreeCalibration) (H : LiteralLocalSS F) :
    LiteralFreeFluxRows F :=
  ⟨actual_free_S F,actual_free_T F,actual_free_Z F,actual_free_SS F H⟩

end
end ChargeCalibration

#print axioms ChargeCalibration.actual_free_SS
#print axioms ChargeCalibration.actual_all_four_free_rows
