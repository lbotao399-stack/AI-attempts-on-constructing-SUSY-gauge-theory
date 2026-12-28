import XuGap.ActualMagneticGraphInverse
import XuGap.ActualMagneticGraphProjector
import XuGap.ActualMagneticGraphBound
namespace XuGap.ActualMagneticGraphClosure
noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualMagneticGraphInverse XuGap.ActualMagneticGraphProjector XuGap.ActualMagneticGraphBound
variable {I:Type*} [Fintype I] [DecidableEq I]

def graphF (H C:Matrix I I ℂ) : Matrix I I ℂ :=
  (H+C)*(1+geomTail (Cᴴ*C))*(H+C)ᴴ

theorem graph_exact_weighted_closure (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (hsym:∀ i j,w i j=w j i) (H C:Matrix I I ℂ)
    (hh:H*H=H) (hH:Hᴴ=H) (hc:H*C=0) (ch:C*H=C)
    (a b:ℝ) (ha0:0≤a) (hb0:0≤b) (hb1:b<1)
    (hHr:rowBound w H a) (hHc:colBound w H a)
    (hCr:rowBound w C b) (hCc:colBound w C b) :
    let F:=graphF H C
    let d:=2*b+b*b+(a+b)*(b*b/(1-b*b))*(a+b)
    Fᴴ=F ∧ F*F=F ∧ F*(H+C)=H+C ∧
    rowBound w (F-H) d ∧ colBound w (F-H) d := by
  dsimp
  let E:=Cᴴ*C
  let N:=1+geomTail E
  have hw0 (i j:I):0≤w i j := (by norm_num : (0:ℝ)≤1).trans (hw i j)
  have hE : rowBound w E (b*b) :=
    row_mul w hw0 htri Cᴴ C b b hb0 hb0 (row_adjoint w hsym C b hCc) hCr
  have hb2 : b*b<1 := by nlinarith
  have hl : (1+E)*N=1 := geomTail_inverse w hw hdiag htri E (b*b) (by positivity) hb2 hE
  have hr : N*(1+E)=1 := geomTail_inverse_right w hw hdiag htri E (b*b) (by positivity) hb2 hE
  have hp := graph_projection H C N hh hH hc ch hl hr
  change (graphF H C)ᴴ=graphF H C ∧ graphF H C*graphF H C=graphF H C ∧ graphF H C*(H+C)=H+C at hp
  have hn : rowBound w (N-1) (b*b/(1-b*b)) := by
    have he : N-1=geomTail E := by dsimp [N]; abel
    rw [he]
    exact geomTail_row w hw hdiag htri E _ (by positivity) hb2 hE
  have hd := graph_projection_difference H C N hh hH ch
  change graphF H C-H=C+Cᴴ+C*Cᴴ+(H+C)*(N-1)*(H+C)ᴴ at hd
  have hR := graph_difference_row w hw0 htri hsym H C N (graphF H C) a b _ ha0 hb0 (div_nonneg (mul_nonneg hb0 hb0) (sub_nonneg.mpr hb2.le)) hHr hHc hCr hCc hn hd
  have hS : (graphF H C-H)ᴴ=graphF H C-H := by rw [Matrix.conjTranspose_sub,hp.1,hH]
  rw [←two_mul] at hR
  exact ⟨hp.1,hp.2.1,hp.2.2,hR,hermitian_col w hsym _ hS _ hR⟩

#print axioms graph_exact_weighted_closure
end
end XuGap.ActualMagneticGraphClosure
