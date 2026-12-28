import XuGap.ActualDiagonalRawEq13
import XuGap.ActualRawEq13SpinVariation
import XuGap.AxisMotion
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
omit [CompleteSpace H] in
theorem actualAdjoint_cutCore_commute (A B:Module.End ℂ S.resolution.smooth)
    (hAB:∀ x y:S.resolution.smooth,⟪(A x:H),(y:H)⟫_ℂ=⟪(x:H),(B y:H)⟫_ℂ)
    {E:ℝ} (_hE:0≤E)
    (hA:∀ x:S.resolution.smooth,S.cut E x=(x:H)→S.cut E (A x)=(A x:H))
    (hB:∀ x:S.resolution.smooth,S.cut E x=(x:H)→S.cut E (B x)=(B x:H))
    (x:S.resolution.smooth) :
    S.cut E (A x)=(A (originalSmoothCut S E x):H) := by
  have hfix (v:H): S.cut E (originalSmoothCut S E v)=(originalSmoothCut S E v:H) := by
    change S.cut E (S.cut E v)=S.cut E v
    rw [← ContinuousLinearMap.mul_apply,S.nested le_rfl]
  have hBA (x y:S.resolution.smooth):⟪(B x:H),(y:H)⟫_ℂ=⟪(x:H),(A y:H)⟫_ℂ := by
    rw [← inner_conj_symm,← hAB,inner_conj_symm]
  apply ext_inner_left ℂ
  intro y
  rw [← (S.cut_band E).hermitian]
  change ⟪(originalSmoothCut S E y:H),(A x:H)⟫_ℂ=⟪y,(A (originalSmoothCut S E x):H)⟫_ℂ
  rw [← hBA,← hB _ (hfix y),(S.cut_band E).hermitian]
  change ⟪(B (originalSmoothCut S E y):H),(originalSmoothCut S E x:H)⟫_ℂ=_
  rw [hBA]
  change ⟪S.cut E y,(A (originalSmoothCut S E x):H)⟫_ℂ=_
  rw [(S.cut_band E).hermitian,hA _ (hfix x)]

variable (e:ℕ→ℝ) (he:∀ n,0<e n)
def actualOriginalQ (b:Bool) (i:Fin 2) : ℕ→Module.End ℂ S.resolution.smooth :=
  fun n=>(↑(Real.sqrt (e n)⁻¹):ℂ) • (if b then X.fields.susy.bar i else X.fields.susy.Q i)
def actualOriginalP (j:Fin 4) : ℕ→Module.End ℂ S.resolution.smooth :=
  fun n=>(↑((e n)⁻¹):ℂ) • X.fields.susy.P j
def actualOriginalGrade : ℕ→Module.End ℂ S.resolution.smooth := fun _=>X.fields.grade.core

include he in
theorem actualOriginalQ_cut (b:Bool) (i:Fin 2) (n:ℕ) (E:ℝ) (hE:0≤E)
    (x:S.resolution.smooth) :
    S.cut (e n*E) (actualOriginalQ X e b i n x)=
      (actualOriginalQ X e b i n (originalSmoothCut S (e n*E) x):H) := by
  have h0:0≤e n*E:=mul_nonneg (he n).le hE
  unfold actualOriginalQ
  simp only [LinearMap.smul_apply,Submodule.coe_smul,map_smul]
  congr 1
  cases b
  · simp only [Bool.false_eq_true,if_false]
    exact actualAdjoint_cutCore_commute _ _ (fun x y=>X.fields.susy.adj i x y) h0
      (fun x hx=>(X.fields.susy.preserve X.energy h0 hx i).1)
      (fun x hx=>(X.fields.susy.preserve X.energy h0 hx i).2) x
  · simp only [if_true]
    exact actualAdjoint_cutCore_commute _ _ (fun x y=>X.fields.susy.adj_bar i x y) h0
      (fun x hx=>(X.fields.susy.preserve X.energy h0 hx i).2)
      (fun x hx=>(X.fields.susy.preserve X.energy h0 hx i).1) x

include he in
theorem actualOriginalQ_band (b:Bool) (i:Fin 2) (n:ℕ) (E:ℝ) (hE:0≤E)
    (x:S.resolution.smooth) (hx:S.cut (e n*E) x=(x:H)) :
    ‖actualOriginalQ X e b i n x‖≤2*(1+E)*‖x‖ := by
  have h0:0≤e n*E:=mul_nonneg (he n).le hE
  have hB:=X.fields.susy.charge_bound x i h0 (X.energy.low _ h0 x hx)
  have hQ : ‖(if b then X.fields.susy.bar i else X.fields.susy.Q i) x‖≤2*Real.sqrt (e n*E)*‖x‖ := by
    cases b
    · exact hB.1
    · exact hB.2
  unfold actualOriginalQ
  rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hQ (Real.sqrt_nonneg _)).trans ?_
  rw [show Real.sqrt (e n)⁻¹*(2*Real.sqrt (e n*E)*‖x‖)=
    2*(Real.sqrt (e n)⁻¹*Real.sqrt (e n*E))*‖x‖ by ring,
    ← Real.sqrt_mul (inv_nonneg.mpr (he n).le),← mul_assoc,inv_mul_cancel₀ (he n).ne',one_mul]
  have hs:Real.sqrt E≤1+E:=by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith
  gcongr

include he in
theorem actualOriginalQ_rawEq13 (b:Bool) (i:Fin 2) :
    ActualRawEq13 S e (actualOriginalQ X e b i) 1 :=
  actualDiagonal_rawEq13 S e he (actualOriginalQ X e b i)
    (actualOriginalQ_cut X e he b i) (C:=2) (by norm_num) 1 (by
      intro n E hE x hx
      simpa using actualOriginalQ_band X e he b i n E hE x hx)

 
theorem actualOriginalP_cut (j:Fin 4) (n:ℕ) (E:ℝ) (_hE:0≤E)
    (x:S.resolution.smooth) :
    S.cut (e n*E) (actualOriginalP X e j n x)=
      (actualOriginalP X e j n (originalSmoothCut S (e n*E) x):H) := by
  unfold actualOriginalP
  simp only [LinearMap.smul_apply,Submodule.coe_smul,map_smul]
  congr 1
  exact (X.generator_map j (S.cut (e n*E)) x (originalSmoothCut S (e n*E) x) rfl
    (fun t=>(S.U_cut _ _).symm)).symm

include he in
theorem actualOriginalP_band (j:Fin 4) (n:ℕ) (E:ℝ) (hE:0≤E)
    (x:S.resolution.smooth) (hx:S.cut (e n*E) x=(x:H)) :
    ‖actualOriginalP X e j n x‖≤2*(1+E)*‖x‖ := by
  have h0:0≤e n*E:=mul_nonneg (he n).le hE
  have hc:=actualOriginalP_cut X e j n E hE x
  have hfix:originalSmoothCut S (e n*E) x=x:=Subtype.ext hx
  rw [hfix] at hc
  have hm:‖S.read (momentumSymbol j (e n*E))‖≤e n*E := by
    apply S.future_cost (momentum_bounded _ _) h0
    intro p hp
    unfold momentumSymbol
    split
    next hh =>
      rw [Complex.norm_real]
      exact (component_future j p hp).trans hh.2
    · simpa using h0
  have hbound:‖X.fields.susy.P j x‖≤e n*E*‖x‖:=by
    have h:=X.generator_map j (S.cut (e n*E)) x x hx.symm
      (fun t=>(S.U_cut _ _).symm)
    change ‖(X.fields.susy.P j x:H)‖≤_
    rw [h,X.generators j _ h0 x]
    exact (S.read _).le_of_opNorm_le hm x
  unfold actualOriginalP
  rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (he n).le)]
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (he n).le)).trans ?_
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ (he n).ne',one_mul]
  gcongr
  linarith

include he in
theorem actualOriginalP_rawEq13 (j:Fin 4) :
    ActualRawEq13 S e (actualOriginalP X e j) 1 :=
  actualDiagonal_rawEq13 S e he (actualOriginalP X e j)
    (actualOriginalP_cut X e j) (C:=2) (by norm_num) 1 (by
      intro n E hE x hx
      simpa using actualOriginalP_band X e he j n E hE x hx)

include he in
theorem actualOriginalGrade_cut (n:ℕ) (E:ℝ) (hE:0≤E)
    (x:S.resolution.smooth) :
    S.cut (e n*E) (actualOriginalGrade X n x)=
      (actualOriginalGrade X n (originalSmoothCut S (e n*E) x):H) := by
  have h0:0≤e n*E:=mul_nonneg (he n).le hE
  have hcomm:Commute (X.fields.grade.core) (X.fields.susy.P 0):=by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact (X.generator_map 0 X.fields.grade.sign v (X.fields.grade.core v) rfl (fun t=>X.grading _)).symm
  have hfix (v:S.resolution.smooth)(hv:S.cut (e n*E) v=(v:H)):
      S.cut (e n*E) (X.fields.grade.core v)=(X.fields.grade.core v:H) := by
    -- use original energy bound for every power, then cutoff characterization
    exact X.energy.preserve h0 X.fields.grade.core hcomm.symm (C:=1) (by norm_num) (fun z _=>by rw [X.fields.grade.core_norm,one_mul]) hv
  exact actualAdjoint_cutCore_commute _ _
    (fun u v=>by
      change ⟪X.fields.grade.sign u,v⟫_ℂ=⟪(u:H),X.fields.grade.sign v⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_left,X.fields.grade.hermitian])
    h0 hfix hfix x

include he in
theorem actualOriginalGrade_rawEq13 :
    ActualRawEq13 S e (actualOriginalGrade X) 0 :=
  actualDiagonal_rawEq13 S e he (actualOriginalGrade X)
    (actualOriginalGrade_cut X e he) (C:=1) zero_le_one 0 (by
      intro n E hE x hx
      simp [actualOriginalGrade,X.fields.grade.core_norm])

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalGrade_cut
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalGrade_rawEq13
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalP_cut
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalP_band
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalP_rawEq13
#print axioms XuGap.ActualUltraPreHilbert.actualAdjoint_cutCore_commute
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalQ_cut
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalQ_band
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalQ_rawEq13
end ActualUltraPreHilbert
end XuGap
