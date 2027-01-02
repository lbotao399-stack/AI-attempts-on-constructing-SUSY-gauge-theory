import ActualOrdinaryA0StationaryVectorPair432

/-! Same actual A0 per-fiber energy identity, using literal
actual alias stationary fine and coarse residual equations.
Source-only until native imports combined and replayed.
The complex adjoint filter hypothesis is the real-mesh
conjugation receipt, not holomorphic star on a contour. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
  (p:HistMomentum)(b:Fin 4→ℂ)
local notation "a" => actualA0AliasVector432 S step p b
local notation "R" => actualA0CoarseResidual432 S step p b
local notation "H" => fun i:Fin 4=>∑j:Fin 4,
  actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p i j*b j
local notation "q" => fun i:Fin 4=>∑l:HistAlias step.L,
  histFilter step.L step.J (histAliasMomentum step.L p l) i*a l i

theorem actualA0FiberEnergyJan02
    (h:ActualA0PhysicalStationary432 S step p)(hκ:step.κ≠0)
    (hstar:∀l:HistAlias step.L,∀i:Fin 4,
       histFilterStar step.L step.J (histAliasMomentum step.L p l) i=
          star (histFilter step.L step.J (histAliasMomentum step.L p l) i)):
    (∑l:HistAlias step.L,∑i:Fin 4,
      star (a l i)*((step.L:ℂ)^4*(∑j:Fin 4,
        actualHistCurvatureK432 S (histAliasMomentum step.L p l) i j*a l j)))
      +(∑i:Fin 4,star (R i)*((step.κ:ℂ)*R i))
       = ∑i:Fin 4,star (b i)*H i := by
  classical
  have hk:(step.κ:ℂ)≠0:=by exact_mod_cast hκ
  have hr(i:Fin 4):(step.κ:ℂ)*R i=-(H i):=by
    rw [actualA0CoarseResidualRead432 S step p h b i]
    field_simp [hk] <;> ring
  have hq(i:Fin 4):q i=b i+R i:=by
    unfold actualA0CoarseResidual432
    ring
  calc
    _ = (∑l:HistAlias step.L,∑i:Fin 4,
      star (a l i)*(histFilterStar step.L step.J (histAliasMomentum step.L p l) i*H i))
      + (∑i:Fin 4,star (R i)*(-(H i))) := by
      simp_rw [actualA0FineVectorKernelRead432 S step p h b,hr]
    _ = (∑i:Fin 4,star (q i)*H i)+(∑i:Fin 4,star (R i)*(-(H i))) := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp_rw [hstar,←mul_assoc,←map_mul,←Finset.sum_mul,←map_sum]
      apply congrArg (fun x:ℂ=>star x*H i)
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = _ := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hq,map_add]
      ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0FiberEnergyJan02
