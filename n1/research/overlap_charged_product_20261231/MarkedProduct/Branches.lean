import MarkedProduct.Original

/-! Keep the two ordered mixed terms separate and account for both same-charge terms on the six-dimensional mass and current block. -/

noncomputable section

open Filter Topology Set Function
open MeasureTheory
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning ChargedWave

namespace MarkedProduct

abbrev Six := Fin 6 → ℂ

def rightMass : Six := Pi.single (0 : Fin 6) 1
def leftMass : Six := Pi.single (1 : Fin 6) 1
def vector : Six := rightMass + leftMass

theorem vector_ne : vector ≠ 0 := by
  intro e
  have h := congrFun e 0
  norm_num [vector, rightMass, leftMass, Pi.single_apply] at h

theorem on_sum {M : Six →ₗ[ℂ] Six} {L v : ℝ} {a b : ℂ}
    (p : (L:ℂ)^3 • M rightMass = a • rightMass + b • leftMass)
    (q : (L:ℂ)^3 • M leftMass = b • rightMass + a • leftMass)
    (z : a+b = (v:ℂ)) : (L:ℂ)^3 • M vector = (v:ℂ) • vector := by
  rw [vector,map_add,smul_add,p,q,← z,add_smul,smul_add,smul_add]
  abel

abbrev Form := Six →ₗ[ℂ] Six →ₗ[ℂ] ℂ

def centered (F : ℕ → Form) (mesh : ℝ) (x y : Six) (m : ℕ) :=
  (mesh:ℂ)^4 * F m x y

def mixed (r : Rates) (a h I : ℝ) (m : ℕ) :=
  (fraction a r.L (radius h m) (tier a h r.L m):ℂ)^2 * target I / 2

structure Channels (r : Rates) (a h mesh I : ℝ) (F : ℕ → Form) : Prop where
  pp : Tendsto (centered F mesh rightMass rightMass) atTop (𝓝 0)
  pm : Tendsto (fun m => centered F mesh rightMass leftMass m - mixed r a h I m) atTop (𝓝 0)
  mp : Tendsto (fun m => centered F mesh leftMass rightMass m - mixed r a h I m) atTop (𝓝 0)
  mm : Tendsto (centered F mesh leftMass leftMass) atTop (𝓝 0)

theorem sum_error {F : ℕ → Form} {r : Rates} {a h mesh I : ℝ} (s : Channels r a h mesh I F) :
    Tendsto (error r a h mesh I vector F) atTop (𝓝 0) := by
  have t := (s.pp.add s.pm).add (s.mp.add s.mm)
  simp only [add_zero] at t
  apply t.congr
  intro m
  simp only [error,vector,centered,mixed,map_add,LinearMap.add_apply]
  ring

end MarkedProduct

#print axioms MarkedProduct.vector_ne
#print axioms MarkedProduct.on_sum
#print axioms MarkedProduct.sum_error
