import ChiralEnergy

/-!
# Projection onto the vacuum modulo chiral energy images

For a chiral vector take the residual after orthogonal projection
onto the closed energy image. Each energy cutoff of that residual
has zero energy. Use the uniqueness in the sector and exhaust.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose
open scoped InnerProduct
variable {g : Generators m} {φ : Grading s} (q : Charges g φ)
    {x y : D} {a b : H} {A B : Ops D}


theorem residual_vacuum (ha : a ∈ (chiralEnergy q)ᗮ)
    (hk : ∀ e, ∀ he : 0 ≤ e, s.cut.core he a ∈ chiralCore q) :
    a ∈ Submodule.span ℂ ({(s.Ω:H)} : Set H) := by
  apply (Submodule.span ℂ ({(s.Ω:H)} : Set H)).closed_of_finiteDimensional.mem_of_tendsto
    (s.exhaust a)
  refine Eventually.of_forall fun n => ?_
  have he : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  let u := s.cut.core he a
  have h : s.cut.core he u = u := Subtype.ext (s.cut.core_fixed he a)
  have fixed : s.P n (s.energy u) = (s.energy u : H) := by
    rw [s.cut.reduce _ he]
    exact congrArg (fun x => (s.energy x : H)) h
  refine s.unique u (energy_zero q ?_)
  change ⟪s.P n a,(s.energy u : H)⟫_ℂ = 0
  rw [s.cut.hermitian _ he,fixed]
  exact (Submodule.mem_orthogonal' _ _).mp ha _ (energy_member q (hk n he))

theorem chiral_split (h : x ∈ chiralCore q) :
    ∃ a : H, a ∈ chiralEnergy q ∧ ∃ z : ℂ, (x:H) - a = z • (s.Ω:H) := by
  let K := chiralEnergy q
  have hK : IsClosed (K : Set H) := isClosed_closure
  letI : CompleteSpace K := hK.completeSpace_coe
  let a := K.orthogonalProjection (x:H)
  have hz : (x:H) - (a:H) ∈ Submodule.span ℂ ({(s.Ω:H)} : Set H) := by
    apply residual_vacuum q (K.sub_orthogonalProjection_mem_orthogonal _)
    intro e he
    rw [map_sub]
    refine (chiralCore q).sub_mem ?_ (chiral_limit q a.property he)
    rw [chiral_iff]
    exact fun i => Subtype.ext (chiral_cut q he h i)
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,a.property,z,hz.symm⟩

theorem orthogonal_energy (h : ∀ i, q.physical.Q i y = 0)
    (ha : a ∈ chiralEnergy q) : ⟪(y:H),a⟫_ℂ = 0 := by
  apply closure_minimal (s := ((chiralCore q).map (D.subtype.comp s.energy) : Set H))
    (t := {u : H | ⟪(y:H),u⟫_ℂ = 0}) _ (isClosed_eq (continuous_const.inner continuous_id)
      continuous_const) ha
  rintro _ ⟨u,hu,rfl⟩
  change ⟪y,s.energy u⟫_ℂ = 0
  rw [← q.time]
  apply (mul_eq_zero.mp (show (4:ℂ) * ⟪y,q.physical.P 0 u⟫_ℂ = 0 from ?_)).resolve_left
    (by norm_num)
  rw [← inner_smul_right,← LinearMap.smul_apply,← q.physical.trace,
    LinearMap.sum_apply,inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
    (chiral_iff q).mp hu i,map_zero,zero_add,← q.physical.adj,h,inner_zero_left]

theorem chiral_factor (hx : x ∈ chiralCore q) (hy : ∀ i, q.physical.Q i y = 0) :
    ⟪y,x⟫_ℂ = ⟪y,s.Ω⟫_ℂ * ⟪s.Ω,x⟫_ℂ := by
  obtain ⟨a,ha,z,hz⟩ := chiral_split q hx
  have h : (x:H) = z • (s.Ω:H) + a := sub_eq_iff_eq_add.mp hz
  change ⟪(y:H),(x:H)⟫_ℂ = ⟪(y:H),(s.Ω:H)⟫_ℂ * ⟪(s.Ω:H),(x:H)⟫_ℂ
  rw [h,inner_add_right,inner_add_right,orthogonal_energy q hy ha,
    orthogonal_energy q (y := s.Ω) (fun i => (q.vacuum i).1) ha,inner_smul_right,
    inner_smul_right,inner_self_eq_norm_sq_to_K,Submodule.norm_coe,s.unit]
  simp [mul_comm]

#print axioms XuGap.EnergyUnits.residual_vacuum
#print axioms XuGap.EnergyUnits.chiral_split
#print axioms XuGap.EnergyUnits.orthogonal_energy
#print axioms XuGap.EnergyUnits.chiral_factor
end EnergyUnits
end XuGap
