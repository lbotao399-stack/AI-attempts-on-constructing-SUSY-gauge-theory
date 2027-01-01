import ReadingFit.Paths
import ReadingFit.Even

/-! An alternating finite stencil with two spinor slots. The root contraction is invariant under arbitrary local SU(2) gauge changes. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

open Matrix XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01

variable {d : ℕ}

def bilinear (f h : Weights d) (U : GridLinks) (x y : Sections d) : ℂ :=
  draw f (frame d U) x ⬝ᵥ draw h (frame d U) y -
    draw f (frame d U) y ⬝ᵥ draw h (frame d U) x

theorem local_invariant (f h : Weights d) (U : GridLinks) (g : Multi → SU2)
    (x y : Sections d) :
    bilinear f h (gridGauge g U) (turned (fun z => g (powers z)) x)
      (turned (fun z => g (powers z)) y) = bilinear f h U x y := by
  simp only [bilinear,frame_gauge,draw_root,adjoint_dot]

theorem local_alternating (f h : Weights d) (U : GridLinks) (x y : Sections d) :
    bilinear f h U x y = -bilinear f h U y x := by simp [bilinear]

def siteTest (d : ℕ) (p : Atom) : Sections d := fun z j a =>
  if j=p.2.1 ∧ a=p.2.2 then gridPower p.1 z else 0

def siteRow (f : Weights d) (a : Fin 3) (p : Atom) : ℂ :=
  if p.2.2=a then moment f p.1 p.2.1 else 0

theorem site_moment (f : Weights d) (p : Atom) (a : Fin 3) :
    draw f (frame d 1) (siteTest d p) a = siteRow f a p := by
  by_cases e : a=p.2.2
  · simp [draw,frame_one,adjoint_one,siteTest,siteRow,moment,Finset.sum_apply,e]
  · simp [draw,frame_one,adjoint_one,siteTest,siteRow,moment,Finset.sum_apply,e,Ne.symm e]

def localArray (f h : Weights d) : ArrayRow := ∑ a, alternating (siteRow f a) (siteRow h a)

theorem local_flat (f h : Weights d) (p q : Atom) :
    localArray f h [p,q] = bilinear f h 1 (siteTest d p) (siteTest d q) := by
  simp only [bilinear,dotProduct,site_moment,localArray,Finset.sum_apply,alternating,
    Finset.sum_sub_distrib]

end ReadingFit

#print axioms ReadingFit.local_invariant
#print axioms ReadingFit.local_alternating
#print axioms ReadingFit.site_moment
#print axioms ReadingFit.local_flat
