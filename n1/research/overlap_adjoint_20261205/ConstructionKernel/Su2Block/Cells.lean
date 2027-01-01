import Su2Construction.TestData

/-! The physical factor-three lattice. Cell coordinates use the prescribed fundamental cube and the original four spin cuts. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def cells (n : ℕ) : Site n × Site 3 ≃ Site (n*3) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr finProdFinEquiv
      ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv
        ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)))))

def axis (μ : Fin 4) (i : Fin 3) : Site 3 :=
  (if μ=0 then i else 0, if μ=1 then i else 0, if μ=2 then i else 0, if μ=3 then i else 0)

def piece (e : Link n) (i : Fin 3) : Link (n*3) :=
  (cells n (e.1,axis e.2 i), e.2)

theorem cell_coord (x : Site n) (u : Site 3) (μ : Fin 4) :
    coord (cells n (x,u)) μ = finProdFinEquiv (coord x μ,coord u μ) := by
  fin_cases μ <;> rfl

theorem axis_self (μ : Fin 4) (i : Fin 3) : coord (axis μ i) μ = i := by
  fin_cases μ <;> rfl

theorem axis_zero (μ : Fin 4) : axis μ 0 = 0 := by simp [axis]

theorem piece_injective {e e' : Link n} {i j : Fin 3} :
    piece e i = piece e' j ↔ e = e' ∧ i = j := by
  rcases e with ⟨x,μ⟩
  rcases e' with ⟨y,ν⟩
  constructor
  · intro h
    have he : μ = ν := congrArg Prod.snd h
    subst ν
    obtain ⟨rfl,hu⟩ := Prod.mk.inj ((cells n).injective (congrArg Prod.fst h))
    exact ⟨rfl,by simpa only [axis_self] using congrArg (fun u => coord u μ) hu⟩
  rintro ⟨h,rfl⟩
  rw [h]

def fineGeometry (d : Geometry) : Geometry :=
  ⟨d.n*3, by have := d.lower; omega, d.even.mul_right _⟩

def fineRegulator (r : FixedRegulator) : FixedRegulator :=
  ⟨fineGeometry r.geometry,r.spacing / 3,div_pos r.spacing_pos (by norm_num),r.beta,r.beta_nonneg⟩

end XuGap.Su2Construction.Block
end
