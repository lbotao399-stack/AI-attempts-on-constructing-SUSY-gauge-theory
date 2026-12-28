import PairedGrid
import ColorRead

/-!
# The literal spin and color dimensions and antiunitary

Use color outside spin in the site product. At the ordered field
indices (site, spin, color) this is the identity on entries.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site spinJ gradingSpin)
open Module
open Matrix

abbrev Fiber := Grid (Fin 3) (EuclideanSpace ℂ (Fin 4))
abbrev FiberPlus := Grid (Fin 3) (EuclideanSpace ℂ (Fin 2))

def physicalJ (u : Fiber) : Fiber := asSite.symm fun j =>
  asSite.symm (spinJ.mulVec (fun i => star (u j i)))

theorem physicalJ_apply (u : Fiber) (j : Fin 3) (i : Fin 4) :
    physicalJ u j i = ![star (u j 1),-star (u j 0),star (u j 3),-star (u j 2)] i :=
  congrFun (pair_rule (fun k => star (u j k))) i

theorem physicalJ_square (u : Fiber) : physicalJ (physicalJ u) = -u := by
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [physicalJ_apply]

theorem physicalJ_anti (u v : Fiber) : ⟪physicalJ u,physicalJ v⟫_ℂ = star ⟪u,v⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,star_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [PiLp.inner_apply, RCLike.inner_apply', Fin.sum_univ_four, physicalJ_apply]
  ring

variable {n : ℕ}

def embedPlus (n : ℕ) : Grid (Site n) FiberPlus →ₗ[ℂ] Grid (Site n) Fiber where
  toFun v := asSite.symm fun x => asSite.symm fun j => !₂[v x j 0,v x j 1,0,0]
  map_add' v w := by
    apply PiLp.ext
    intro x
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [asSite]
  map_smul' t v := by
    apply PiLp.ext
    intro x
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [asSite]

def physicalPlus (n : ℕ) := LinearMap.range (embedPlus n)

theorem embedPlus_apply (u : Grid (Site n) FiberPlus) (x : Site n) (j : Fin 3) :
    embedPlus n u x j = !₂[u x j 0,u x j 1,0,0] := rfl

theorem embedPlus_injective (n : ℕ) : Function.Injective (embedPlus n) := by
  intro v w h
  apply PiLp.ext
  intro x
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  have e := congrArg (fun z : Grid (Site n) Fiber => z x j) h
  change embedPlus n v x j = embedPlus n w x j at e
  rw [embedPlus_apply,embedPlus_apply] at e
  fin_cases i
  · exact congrArg (fun z : EuclideanSpace ℂ (Fin 4) => z 0) e
  · exact congrArg (fun z : EuclideanSpace ℂ (Fin 4) => z 1) e

theorem grid_rank {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] :
    finrank ℂ (Grid ι V) = Fintype.card ι * finrank ℂ V := by
  rw [(asSite (ι := ι) (E := V)).finrank_eq]
  rw [Module.finrank_pi_fintype]
  simp

theorem physicalPlus_rank (n : ℕ) : finrank ℂ (physicalPlus n) = 6*n^4 := by
  have a := (embedPlus n).finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (embedPlus_injective n), finrank_bot, add_zero] at a
  unfold physicalPlus
  rw [a,grid_rank]
  unfold FiberPlus
  rw [grid_rank,finrank_euclideanSpace_fin]
  simp [XuGap.ActualFiniteSU2OverlapU01.Site]
  ring

theorem physicalPlus_grade (v : Grid (Site n) Fiber) (h : v ∈ physicalPlus n)
    (x : Site n) (j : Fin 3) :
    gradingSpin.mulVec (fun i => v x j i) = (fun i => v x j i) := by
  obtain ⟨u,rfl⟩ := h
  rw [embedPlus_apply,grading_rule]
  funext i
  fin_cases i <;> simp

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.physicalJ_apply
#print axioms XuGap.MagneticGrid.physicalJ_square
#print axioms XuGap.MagneticGrid.physicalJ_anti
#print axioms XuGap.MagneticGrid.embedPlus_apply
#print axioms XuGap.MagneticGrid.embedPlus_injective
#print axioms XuGap.MagneticGrid.grid_rank
#print axioms XuGap.MagneticGrid.physicalPlus_rank
#print axioms XuGap.MagneticGrid.physicalPlus_grade
