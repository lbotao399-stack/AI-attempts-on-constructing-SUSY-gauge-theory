import RnkProbe

/-!
# Scalar and finite exterior evaluations of a free superalgebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

def scalarSub (f : Module.Dual ℂ U) : Sup U W →ₐ[ℂ] Sup U W :=
  lift ((Algebra.linearMap ℂ _).comp f) od
    ⟨fun u _ => Algebra.commutes (f u) _, fun u _ => Algebra.commutes (f u) _,od_od⟩

def superRead {m : ℕ} (f : Module.Dual ℂ U) (g : W →ₗ[ℂ] Fin m → ℂ) :
    Sup U W →ₐ[ℂ] Smooth.Grassmann m :=
  lift ((Algebra.linearMap ℂ _).comp f) ((ExteriorAlgebra.ι ℂ).comp g)
    ⟨fun u _ => Algebra.commutes (f u) _,fun u _ => Algebra.commutes (f u) _,
      fun v w => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (g v) (g w))⟩

def recoverOdd {m : ℕ} (h : (Fin m → ℂ) →ₗ[ℂ] W) : Smooth.Grassmann m →ₐ[ℂ] Sup U W :=
  ExteriorAlgebra.lift ℂ ⟨od.comp h,fun x => by
    have t : od (h x) * od (h x) = -(od (h x) * od (h x) : Sup U W) := od_od _ _
    exact (smul_eq_zero.mp (show (2:ℂ) • (od (h x) * od (h x) : Sup U W) = 0 by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp t)).resolve_left (by norm_num)⟩

theorem sub_read {m : ℕ} (f : Module.Dual ℂ U) (g : W →ₗ[ℂ] Fin m → ℂ)
    (h : (Fin m → ℂ) →ₗ[ℂ] W) (x : Sup U W) :
    recoverOdd h (superRead f g x) = scalarSub f (sub .id (h.comp g) x) := by
  change ((recoverOdd h).comp (superRead f g)) x =
    ((scalarSub f).comp (sub .id (h.comp g))) x
  apply Recon.Free.hom_ext
  · intro u
    simp only [AlgHom.comp_apply,superRead,lift_ev,LinearMap.comp_apply,Algebra.linearMap_apply,
      AlgHom.commutes,sub,LinearMap.id_apply,scalarSub]
  · intro w
    simp only [AlgHom.comp_apply,superRead,lift_od,LinearMap.comp_apply,recoverOdd,
      ExteriorAlgebra.lift_ι_apply,sub,scalarSub]

#print axioms LinearJets.scalarSub
#print axioms LinearJets.superRead
#print axioms LinearJets.recoverOdd
#print axioms LinearJets.sub_read
end LinearJets
