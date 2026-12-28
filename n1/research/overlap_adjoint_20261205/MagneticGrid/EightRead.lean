import DirectColors
import PaletteWord
import OrbitDelay

/-!
# The exact unperturbed P word on a subspace of codimension at most eight
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 710000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000

open Module
open XuGap.MagneticSpin947 (Spin)
variable {n t : ℕ} [NeZero n] [NeZero t]
variable (h : n=1*n) (g : n=2*t)
open Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Site Op)
variable {k : ℕ}

def splitColors (n : ℕ) [NeZero n] :=
  fieldColors (chargeSite false n) (chargeSite true n) (neutralSite n)

def eightRead (k : ℕ) :=
  ((chargedTest h g false k).prodMap ((chargedTest h g true k).prodMap (neutralTest n k))).comp
    (splitColors n).symm.toLinearMap

theorem read_dimension {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : E →ₗ[ℂ] V × V × Spin) (a : finrank ℂ V ≤ 2) :
    finrank ℂ (LinearMap.ker R)ᗮ ≤ 8 := by
  have s := (LinearMap.ker R).finrank_add_finrank_orthogonal
  have u := R.finrank_range_add_finrank_ker
  have v := (LinearMap.range R).finrank_le
  rw [finrank_prod,finrank_prod,flat_size] at v
  omega

theorem eight_small (a : 32 ≤ n) (k : ℕ) :
    finrank ℂ (LinearMap.ker (eightRead h g k))ᗮ ≤ 8 := by
  exact read_dimension (eightRead h g k) (charge_size h g a rfl rfl)

theorem eight_zero (u : Layer n) (v : Layer n) (w : FlatGrid n)
    (z : eightRead h g k (splitColors n (u,v,w)) = 0) :
    chargedTest h g false k u = 0 ∧ chargedTest h g true k v = 0 ∧ neutralTest n k w = 0 := by
  rw [eightRead,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at z
  exact ⟨congrArg Prod.fst z,congrArg (fun t => t.2.1) z,congrArg (fun t => t.2.2) z⟩

theorem eight_floor (a : 32 ≤ n) (l : orbitDelay ≤ n) (f : Fields n)
    (z : eightRead h g k f = 0) :
    (n:ℝ)⁻¹/2*‖f‖ ≤ ‖word k (seam (reference 0 n)) (asSite f)‖ := by
  obtain ⟨⟨u,v,w⟩,rfl⟩ := (splitColors n).surjective f
  obtain ⟨p,q,r⟩ := eight_zero h g u v w z
  have x := pow_le_pow_left₀ (by positivity) (charged_floor h g a l false k u p) 2
  have y := pow_le_pow_left₀ (by positivity) (charged_floor h g a l true k v q) 2
  have c := pow_le_pow_left₀ (by positivity) (neutral_floor l k w r) 2
  let J := palette (chargeSite false n) (chargeSite true n) (neutralSite n)
  change (n:ℝ)⁻¹/2*‖J (u,v,w)‖ ≤ ‖word k _ (asSite (J (u,v,w)))‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  unfold J
  rw [word_palette (upper_match h g) (lower_match h g) (neutral_match n),mul_pow,
    palette_norm,palette_norm,mul_add,mul_add,←mul_pow,←mul_pow,←mul_pow]
  exact add_le_add (add_le_add x y) c

theorem full_kernel (a : 32 ≤ n) (e : Even n) (l : orbitDelay ≤ n) (k : ℕ) :
    ∃ K : Submodule ℂ (Fields n), finrank ℂ Kᗮ ≤ 8 ∧
    ∀ f ∈ K, (n:ℝ)⁻¹/2*‖f‖ ≤ ‖word k (seam (reference 0 n)) (asSite f)‖ := by
  obtain ⟨t,b⟩ := e
  haveI : NeZero t := ⟨by omega⟩
  have h : n = 1*n := (one_mul n).symm
  have g : n = 2*t := by omega
  exact ⟨LinearMap.ker (eightRead h g k),eight_small h g a k,
    fun f z => eight_floor h g a l f z⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.read_dimension
#print axioms XuGap.MagneticGrid.eight_small
#print axioms XuGap.MagneticGrid.eight_zero
#print axioms XuGap.MagneticGrid.eight_floor
#print axioms XuGap.MagneticGrid.full_kernel
