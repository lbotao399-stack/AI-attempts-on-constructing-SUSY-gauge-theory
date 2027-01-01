import ActualOriginalSTCurrentCanonicalVector

/-! Exact finite Clifford coefficient identity for the actual old
P_{9/2} curvature derivative reading (not an arbitrary continuum
spin convention). B is the true linear curvature derivative jet.
The native current six-plane dictionary is the same one already
used by the chronological inverse. -/
noncomputable section
namespace LatticeGap.FilledWeightSevenHalves
open FilledCentered
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators Matrix

/-- For a sorted actual curvature plane, rearrange into the
literal repeated-axis and ordered distinct-axis matrices. -/
theorem actualOldGammaReadTriple (μ ρ σ:Fin 4)(h:ρ<σ):
    gammaBivector ρ σ*gammaSpin μ =
      if μ=ρ then -gammaSpin σ else
      if μ=σ then gammaSpin ρ else
      if μ<ρ then gammaSpin μ*gammaSpin ρ*gammaSpin σ else
      if μ<σ then -(gammaSpin ρ*gammaSpin μ*gammaSpin σ) else
        gammaSpin ρ*gammaSpin σ*gammaSpin μ := by
  fin_cases μ <;> fin_cases ρ <;> fin_cases σ <;> norm_num at h <;>
    try norm_num <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [gammaBivector,gammaSpin,Matrix.mul_apply,Fin.sum_univ_four,
      Complex.I_mul_I] 

def actualOldCurvatureJetSpin (B:Fin 4→Fin 4→Fin 4→ℂ):
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ:Fin 4,∑p:Plane,
    B μ p.val.1 p.val.2 • (gammaBivector p.val.1 p.val.2*gammaSpin μ)

def actualOldDivergenceJetSpin (B:Fin 4→Fin 4→Fin 4→ℂ):
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ν:Fin 4,(∑μ:Fin 4,B μ μ ν) • gammaSpin ν

/-- The literal Bianchi derivative reading of S is minus the
literal force reading. All six canonical F planes and all
four gamma axes are used; no factor two or additional phase. -/
theorem actualOldCurvatureJetBianchi (B:Fin 4→Fin 4→Fin 4→ℂ)
    (hanti:∀μ ρ σ,B μ σ ρ= -B μ ρ σ)
    (hBianchi:∀μ ρ σ,B μ ρ σ+B ρ σ μ+B σ μ ρ=0):
    actualOldCurvatureJetSpin B = -actualOldDivergenceJetSpin B := by
  have hd:∀μ ρ,B μ ρ ρ=0 := by
    intro μ ρ
    have h:=hanti μ ρ ρ
    linear_combination h/2
  have hsort:∀i j k:Fin 4,B k i j=B j i k-B i j k := by
    intro i j k
    have h:=hBianchi i j k
    rw [hanti j i k] at h
    linear_combination h
  unfold actualOldCurvatureJetSpin actualOldDivergenceJetSpin
  simp only [originalPlaneUniverse,Fin.sum_univ_four]
  simp [actualOldGammaReadTriple,hd,
    hanti 1 0 1,hanti 2 0 2,hanti 3 0 3,
    hanti 2 1 2,hanti 3 1 3,hanti 3 2 3,
    hsort 0 1 2,hsort 0 1 3,hsort 0 2 3,hsort 1 2 3,
    smul_add,add_smul] <;> module

end LatticeGap.FilledWeightSevenHalves
#print axioms LatticeGap.FilledWeightSevenHalves.actualOldCurvatureJetBianchi
