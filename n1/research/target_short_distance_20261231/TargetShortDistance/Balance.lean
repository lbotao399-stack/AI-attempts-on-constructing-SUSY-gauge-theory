import TargetShortDistance.Expand

/-! Move the prescribed real factor on the first insertion to two equal factors. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

theorem balanced (M : Multi 2 V) (x y : V) (q : ℝ) :
    M ![((q^2:ℝ):ℂ) • x,y] = M ![(q:ℂ) • x,(q:ℂ) • y] := by
  have h (a b : ℂ) : M ![a • x,b • y] = (a*b) * M ![x,y] := by
    have e : ![a • x,b • y] = (fun i : Fin 2 => (![a,b] i) • ![x,y] i) := by
      funext i
      fin_cases i <;> rfl
    rw [e,M.map_smul_univ,Fin.prod_univ_two]
    rfl
  have e := h ((q^2:ℝ):ℂ) 1
  rw [one_smul,mul_one] at e
  rw [e,h,Complex.ofReal_pow,pow_two]

theorem balanced_cross (o : Ops V) (M : Multi 4 V) (x y : V) (q : ℝ) :
    M ![o.star y,o.star (((q^2:ℝ):ℂ) • x),((q^2:ℝ):ℂ) • x,y] =
    M ![o.star ((q:ℂ) • y),o.star ((q:ℂ) • x),(q:ℂ) • x,(q:ℂ) • y] := by
  have h (a b : ℝ) :
      M ![o.star ((b:ℂ) • y),o.star ((a:ℂ) • x),(a:ℂ) • x,(b:ℂ) • y] =
        ((a:ℂ) * b)^2 * M ![o.star y,o.star x,x,y] := by
    let d : Fin 4 → ℂ := ![b,a,a,b]
    let X := ![o.star y,o.star x,x,y]
    have e : ![o.star ((b:ℂ) • y),o.star ((a:ℂ) • x),(a:ℂ) • x,(b:ℂ) • y] =
        fun i => d i • X i := by
      rw [map_smulₛₗ,map_smulₛₗ,Complex.conj_ofReal,Complex.conj_ofReal]
      funext i
      fin_cases i <;> rfl
    rw [e,M.map_smul_univ,Fin.prod_univ_four]
    change (b:ℂ) * a * a * b * M X = ((a:ℂ) * b)^2 * M X
    ring
  have z := h (q^2) 1
  rw [Complex.ofReal_one,one_smul,mul_one,Complex.ofReal_pow,pow_two] at z
  rw [Complex.ofReal_pow,pow_two]
  exact z.trans (h q q).symm

end
end TargetReconstruction.ShortTest
