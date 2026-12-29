import XuGap.OriginalU11LowerPauli851

/-! All four physical lower-generator derivatives and the four real
supercharges. Inverse formulas preserve any originally chosen chiral
or antichiral charge under the exact epsilon frame conversion. -/
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} (G : Superalgebra D)

theorem originalPrimaryQ_fromLower851 (i:Fin 2):
    G.Q i = if i=0 then -(originalLowerPauli851 G).bar 1 else
      (originalLowerPauli851 G).bar 0 := by
  fin_cases i <;> simp [originalLowerPauli851,originalLowerBar851]

theorem originalPrimaryBar_fromLower851 (i:Fin 2):
    G.bar i = if i=0 then -(originalLowerPauli851 G).Q 1 else
      (originalLowerPauli851 G).Q 0 := by
  fin_cases i <;> simp [originalLowerPauli851,originalLowerQ851]

def originalRealCharge851 (i:Fin 2) (b:Bool):Module.End ℂ D :=
  if b then Complex.I • (G.Q i-G.bar i) else G.Q i+G.bar i

theorem originalRealCharge_symmetric851 (i:Fin 2) (b:Bool) (x y:D):
    ⟪originalRealCharge851 G i b x,y⟫_ℂ =
      ⟪x,originalRealCharge851 G i b y⟫_ℂ := by
  cases b
  · simp [originalRealCharge851,LinearMap.add_apply,inner_add_left,inner_add_right,
      G.adj,G.adj_bar,add_comm]
  · simp [originalRealCharge851,LinearMap.sub_apply,LinearMap.smul_apply,inner_smul_left,
      inner_smul_right,inner_sub_left,inner_sub_right,G.adj,G.adj_bar,Complex.conj_I]
    ring

theorem originalRealCharge_vacuum851 (Ω:D) (hΩ:G.P 0 Ω=0) (i:Fin 2) (b:Bool):
    originalRealCharge851 G i b Ω=0 := by
  obtain ⟨hq,hb⟩:=G.vacuum Ω hΩ i
  cases b <;> simp [originalRealCharge851,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,hq,hb]

theorem originalRealCharge_Q851 (i:Fin 2):
    (1/2:ℂ) • (originalRealCharge851 G i false -
      Complex.I • originalRealCharge851 G i true) = G.Q i := by
  simp only [originalRealCharge851,Bool.false_eq_true,if_false,if_true,sub_eq_add_neg,
    smul_add,smul_neg,smul_smul,Complex.I_mul_I]
  module

theorem originalRealCharge_Bar851 (i:Fin 2):
    (1/2:ℂ) • (originalRealCharge851 G i false +
      Complex.I • originalRealCharge851 G i true) = G.bar i := by
  simp only [originalRealCharge851,Bool.false_eq_true,if_false,if_true,sub_eq_add_neg,
    smul_add,smul_neg,smul_smul,Complex.I_mul_I]
  module

variable (S:JointSpectrum H) (P:Superalgebra S.resolution.smooth)

theorem originalLowerAllGenerators851
    (h : ∀ (j:Fin 4) (v:S.resolution.smooth),
      HasDerivAt (fun t:ℝ=>S.U (t•coordinateAxis j) v)
        (Complex.I • ((if j=0 then P.P j else -(P.P j)) v:H)) 0) (j:Fin 4):
    IsTranslationGenerator S j ((originalLowerPauli851 P).P j) :=
  actualTranslationGenerator_of_derivative S j (originalLowerP851 P j) (h j)

#print axioms XuGap.NativeSchwartz.originalPrimaryQ_fromLower851
#print axioms XuGap.NativeSchwartz.originalPrimaryBar_fromLower851
#print axioms XuGap.NativeSchwartz.originalRealCharge_symmetric851
#print axioms XuGap.NativeSchwartz.originalRealCharge_vacuum851
#print axioms XuGap.NativeSchwartz.originalRealCharge_Q851
#print axioms XuGap.NativeSchwartz.originalRealCharge_Bar851
#print axioms XuGap.NativeSchwartz.originalLowerAllGenerators851
end XuGap.NativeSchwartz
