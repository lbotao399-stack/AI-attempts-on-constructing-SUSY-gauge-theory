import SlaterFour

/-!
# The two ordered creation slots at an actual lattice root and color
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open scoped ComplexConjugate
variable {u v w t : Fields n} {f g : Site n → ℝ}

abbrev RootColor (n : ℕ) := Site n × Fin 3

def fieldUnit (i : RootColor n) (k : Fin 4) : Fields n :=
  (flatten n).symm (Pi.single (i.1,k,i.2) 1)

theorem unit_entry (i : RootColor n) (k : Fin 4) (u : Fields n) :
    ⟪u,fieldUnit i k⟫_ℂ = star (u i.1 i.2 k) := by
  rw [flatten_inner,fieldUnit,LinearEquiv.apply_symm_apply,dotProduct_single,mul_one]
  rfl

theorem fieldUnit_slot (i : RootColor n) (k : Fin 4) : slotSum (fieldUnit i k) = 1 := by
  rw [slotSum,fieldUnit,LinearEquiv.apply_symm_apply]
  rw [sum_eq_single (i.1,k,i.2)]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

def siteMinor (u v : Fields n) (i : RootColor n) :=
  minorPair u v (fieldUnit i 0) (fieldUnit i 1)

def pairForm (f : Site n → ℝ) (u v : Fields n) : ℂ :=
  ∑ i : RootColor n, (f i.1:ℂ) * siteMinor u v i

theorem minor_at (u v : Fields n) (x : Site n) (j : Fin 3) :
    siteMinor u v (x,j) = -⟪u x j,gridJ physicalJ (plusProjection n v) x j⟫_ℂ := by
  rw [siteMinor,minorPair,unit_entry,unit_entry,unit_entry,unit_entry,gridJ_apply,cut_spin]
  change star (u x j 0)*star (v x j 1)-star (u x j 1)*star (v x j 0) =
    -⟪u x j, -(physicalJ (asSite.symm fun j => !₂[v x j 0,v x j 1,0,0])) j⟫_ℂ
  rw [inner_neg_right,neg_neg,PiLp.inner_apply]
  simp [Fin.sum_univ_four,physicalJ_apply,RCLike.inner_apply',asSite]
  ring

theorem pairForm_eq (f : Site n → ℝ) (u v : Fields n) :
    pairForm f u v = -coeff f (asSite u) (asSite (gridJ physicalJ (plusProjection n v))) := by
  rw [pairForm,Fintype.sum_prod_type,coeff,←sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  change (∑ j, (f x:ℂ)*siteMinor u v (x,j)) =
    -((f x:ℂ)*⟪u x,gridJ physicalJ (plusProjection n v) x⟫_ℂ)
  rw [PiLp.inner_apply,mul_sum,←sum_neg_distrib]
  simp only [minor_at,mul_neg]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.unit_entry
#print axioms XuGap.MagneticGrid.fieldUnit_slot
#print axioms XuGap.MagneticGrid.minor_at
#print axioms XuGap.MagneticGrid.pairForm_eq
