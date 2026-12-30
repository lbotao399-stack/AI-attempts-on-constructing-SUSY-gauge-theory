import FermionTransfer
import PatchAdjoint
import MeshColumn
import MeshMatch

/-!
# Bochner integration against one normalized auxiliary link kernel
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot linkMeasure)
open Filter Topology MeasureTheory
variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

structure Density (n : ℕ) where
  v : Config n → State n
  meas : StronglyMeasurable v
  int : Integrable v (linkMeasure n)

variable (x : Density n) (D : Layer n m) (w : Bond n m)

def Density.cost (x : Density n) := ∫ U, ‖x.v U‖ ∂linkMeasure n

def Density.read (x : Density n) (U : Config n) := (⟪plusKet n,x.v U⟫_ℂ).re

omit [NeZero n] in
theorem Density.read_meas : Measurable x.read := by
  exact Complex.measurable_re.comp (stronglyMeasurable_const.inner x.meas).measurable

theorem Density.read_le (U : Config n) : |x.read U| ≤ ‖x.v U‖ := by
  apply (Complex.abs_re_le_norm _).trans
  exact (norm_inner_le_norm _ _).trans_eq (by rw [plus_unit,one_mul])

theorem Density.read_int : Integrable x.read (linkMeasure n) :=
  x.int.norm.mono' x.read_meas.aestronglyMeasurable (Eventually.of_forall fun U => x.read_le U)

def Density.integrand (x : Density n) (D : Layer n m) (w : Bond n m)
    (U : Config n) (V : Config m) : State m :=
  w.read U V • D.act U (x.v U)

theorem moving_smul {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    [SecondCountableTopology α] [TopologicalSpace.PseudoMetrizableSpace α]
    (A : α → H →ₗ[ℂ] K) (c : Continuous (fun z : α × H => A z.1 z.2))
    (f : α → H) (q : StronglyMeasurable f) : StronglyMeasurable fun z => A z (f z) := by
  have e : StronglyMeasurable (fun z : α => (z,f z)) :=
    (measurable_id (α:=α)).stronglyMeasurable.prodMk q
  exact c.comp_stronglyMeasurable e

theorem Density.integrand_meas : StronglyMeasurable (Function.uncurry (x.integrand D w)) := by
  have a : StronglyMeasurable (fun U => D.act U (x.v U)) :=
    moving_smul D.act D.joint x.v x.meas
  exact w.meas.stronglyMeasurable.smul (a.comp_measurable measurable_fst)

theorem Density.integrand_le (U : Config n) (V : Config m) :
    ‖x.integrand D w U V‖ ≤ ‖x.v U‖ * w.read U V := by
  rw [integrand,norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.pos U V),mul_comm]
  exact mul_le_mul_of_nonneg_right (D.contract _ _) (w.pos _ _)

theorem Density.integrand_int :
    Integrable (Function.uncurry (x.integrand D w)) ((linkMeasure n).prod (linkMeasure m)) := by
  apply (joint_integrable w x.meas.norm.measurable x.int.norm).mono'
    (x.integrand_meas D w).aestronglyMeasurable
  exact Eventually.of_forall fun ⟨U,V⟩ => x.integrand_le D w U V

def Density.forward (x : Density n) (D : Layer n m) (w : Bond n m) : Density m where
  v V := ∫ U, x.integrand D w U V ∂linkMeasure n
  meas := (x.integrand_meas D w).integral_prod_left
  int := (x.integrand_int D w).integral_prod_right

theorem Density.output_norm :
    ∀ᵐ V ∂linkMeasure m, ‖(x.forward D w).v V‖ ≤ w.out (fun U => ‖x.v U‖) V := by
  filter_upwards [(x.integrand_int D w).prod_left_ae,
    (joint_integrable w x.meas.norm.measurable x.int.norm).prod_left_ae] with V hi hj
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hi.norm hj (fun U => x.integrand_le D w U V))

theorem Density.forward_cost : (x.forward D w).cost ≤ x.cost := by
  refine (integral_mono_ae (x.forward D w).int.norm
    (out_integrable w x.meas.norm.measurable x.int.norm) (x.output_norm D w)).trans_eq ?_
  exact out_mass w x.meas.norm.measurable x.int.norm

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Density.read_meas
#print axioms XuGap.MagneticGrid.Centered.Density.read_le
#print axioms XuGap.MagneticGrid.Centered.Density.read_int
#print axioms XuGap.MagneticGrid.Centered.moving_smul
#print axioms XuGap.MagneticGrid.Centered.Density.integrand_meas
#print axioms XuGap.MagneticGrid.Centered.Density.integrand_le
#print axioms XuGap.MagneticGrid.Centered.Density.integrand_int
#print axioms XuGap.MagneticGrid.Centered.Density.output_norm
#print axioms XuGap.MagneticGrid.Centered.Density.forward_cost

/-!
# All output words and exact patch readings after link integration
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot linkMeasure)
open Filter Topology MeasureTheory
variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable (x : Density n) (D : Layer n m) (w : Bond n m)

theorem Density.against (u : State m) :
    ∀ᵐ V ∂linkMeasure m,
      ⟪u,(x.forward D w).v V⟫_ℂ =
      ∫ U, (w.read U V:ℂ) * ⟪u,D.act U (x.v U)⟫_ℂ ∂linkMeasure n := by
  filter_upwards [(x.integrand_int D w).prod_left_ae] with V e
  change Integrable (fun U => x.integrand D w U V) (linkMeasure n) at e
  change ⟪u,∫ U, x.integrand D w U V ∂linkMeasure n⟫_ℂ = _
  rw [←integral_inner e u]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    dsimp only [integrand]
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right]
    rfl

theorem Density.coefficient (l : List (Slot m)) :
    ∀ᵐ V ∂linkMeasure m,
      ⟪ket Y (plusKet m) l,(x.forward D w).v V⟫_ℂ =
      ∫ U, (w.read U V:ℂ) *
        ⟪ket (fun j => row Y (star (D.S U j))) (plusKet n) l,x.v U⟫_ℂ ∂linkMeasure n := by
  filter_upwards [x.against D w (ket Y (plusKet m) l)] with V e
  rw [e]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => congrArg ((w.read U V:ℂ) * ·) ?_
  exact (block_read (physical n) (physical m) _ _ (ket (physical m).Y (physical m).Ω l) _).trans
    (congrArg (fun y => ⟪y,x.v U⟫_ℂ) (pull_word (physical n) (physical m) _ (D.S U) l))

theorem Density.read_forward :
    (x.forward D w).read =ᵐ[linkMeasure m] w.out x.read := by
  filter_upwards [(x.integrand_int D w).prod_left_ae] with V e
  change Integrable (fun U => x.integrand D w U V) (linkMeasure n) at e
  have h : Integrable (fun U => ⟪plusKet m,x.integrand D w U V⟫_ℂ) (linkMeasure n) :=
    (innerSL ℂ (plusKet m)).integrable_comp e
  change (⟪plusKet m,∫ U, x.integrand D w U V ∂linkMeasure n⟫_ℂ).re = _
  rw [←integral_inner e,←RCLike.re_to_complex,←integral_re h]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only [integrand]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,D.vacuum]
  change ((w.read U V:ℂ) * ⟪plusKet n,x.v U⟫_ℂ).re = x.read U * w.read U V
  rw [Complex.re_ofReal_mul,mul_comm]
  rfl

theorem Density.patch_forward (P : PatchTest m) :
    P.read (x.forward D w).read = (w.back P).read x.read := by
  rw [w.adjoint P x.read_meas x.read_int]
  exact integral_congr_ae ((x.read_forward D w).mono fun V h => congrArg (P.f V * ·) h)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Density.against
#print axioms XuGap.MagneticGrid.Centered.Density.coefficient
#print axioms XuGap.MagneticGrid.Centered.Density.read_forward
#print axioms XuGap.MagneticGrid.Centered.Density.patch_forward

/-!
# The original compensated source with all occupation coordinates
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot linkMeasure)
open Filter Topology MeasureTheory
variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

open XuGap.MagneticFock947
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

omit [NeZero n] in
theorem mass_slots (i : RootColor n) (v : State n) :
    chiralPoint i v = -X (i.1,0,i.2) (X (i.1,1,i.2) v) := by
  rw [chiral_apply,single_mass]
  change -plusPair i v = -insertField (fieldUnit i 1) (insertField (-fieldUnit i 0) v)
  rw [show -fieldUnit i 0 = (-1:ℂ) • fieldUnit i 0 by simp,
    insert_scale,neg_one_smul,map_neg]
  exact congrArg Neg.neg (eq_neg_of_add_eq_zero_left (insert_car _ _ _))

variable (b : Micro S) (A B : observables b.side)

def weightedKet (b : Micro S) (A B : observables b.side) (U : Config b.side) :=
  (twistedGauge b.β U:ℂ) • A.val U (B.val U (fineKet U))

theorem weighted_meas : StronglyMeasurable (weightedKet b A B) :=
  (Complex.measurable_ofReal.comp (measurable_twisted b.β)).stronglyMeasurable.smul
    (raw_action A (raw_action B (ket_strong b.side)))

theorem weighted_bound (U : Config b.side) :
    ‖weightedKet b A B U‖ ≤ Real.exp b.β^(6*b.side^4)*(‖A.val U‖*‖B.val U‖) := by
  obtain ⟨_,q,h⟩ := fine_choice U
  rw [weightedKet,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_positive _ _),h]
  refine mul_le_mul (gauge_ceiling _ b.nonneg _) ?_ (norm_nonneg _) (by positivity)
  apply ((A.val U).le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left (((B.val U).le_opNorm _).trans_eq
    (by rw [roster_norm,mul_one])) (norm_nonneg _)

theorem weighted_int : Integrable (weightedKet b A B) (linkMeasure b.side) := by
  obtain ⟨C,hC,u⟩ := raw_bound A
  obtain ⟨D,_,v⟩ := raw_bound B
  refine (integrable_const ((Real.exp b.β)^(6*b.side^4)*(C*D))).mono'
    (weighted_meas b A B).aestronglyMeasurable ?_
  exact Eventually.of_forall fun U => (weighted_bound b A B U).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (u U) (v U) (norm_nonneg _) hC) (by positivity))

def start (b : Micro S) (A B : observables b.side) : Density b.side where
  v U := (Real.exp (-b.u):ℂ) • weightedKet b A B U
  meas := stronglyMeasurable_const.smul (weighted_meas b A B)
  int := (weighted_int b A B).smul (Real.exp (-b.u):ℂ)

theorem start_original (U : Config b.side) :
    ⟪plusKet b.side,(start b A B).v U⟫_ℂ = (Real.exp (-b.u):ℂ) * originalDensity b A B U := by
  simp only [start,weightedKet,inner_smul_right,originalDensity]

def vacuum (b : Micro S) := start b (rawUnit _) (rawUnit _)
def pair (b : Micro S) (f g : MagCoord → ℝ) := start b (rawMass b f) (rawMass b g)
def mesh (b : Micro S) (i j : FlatSite m) :=
  pair b (meshCell m (meshPoint i)) (meshCell m (meshPoint j))

theorem vacuum_read (U : Config b.side) :
    (vacuum b).read U = Real.exp (-b.u) * b.vac.density U := by
  rw [Density.read,vacuum,start_original,originalDensity,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rfl

theorem pair_read (f g : MagCoord → ℝ) (U : Config b.side) :
    (pair b f g).read U = Real.exp (-b.u) * (twistedGauge b.β U * pieceRead U b.mass f g) := by
  rw [Density.read,pair,start_original,originalDensity,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  change Real.exp (-b.u) * (twistedGauge b.β U *
    (⟪plusKet b.side,chiralSum b.mass (testAt b.side f)
      (chiralSum b.mass (testAt b.side g) (fineKet U))⟫_ℂ).re) = _
  rw [chiral_two,pieceRead]

theorem mesh_read (a : 2 < m) (i j : FlatSite m) (U : Config b.side) :
    (mesh b i j).read U = Real.exp (-b.u) * (b.meshColumn a i j).density U := by
  rw [mesh,pair_read]
  rfl

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.mass_slots
#print axioms XuGap.MagneticGrid.Centered.weighted_meas
#print axioms XuGap.MagneticGrid.Centered.weighted_bound
#print axioms XuGap.MagneticGrid.Centered.weighted_int
#print axioms XuGap.MagneticGrid.Centered.start_original
#print axioms XuGap.MagneticGrid.Centered.vacuum_read
#print axioms XuGap.MagneticGrid.Centered.pair_read
#print axioms XuGap.MagneticGrid.Centered.mesh_read

/-!
# Sharp exterior degree contraction after the gauge integral
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot linkMeasure)
open Filter Topology MeasureTheory
variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable (x : Density n) (D : Layer n m) (w : Bond n m)

def projection (n : ℕ) [NeZero n] (d : ℕ) : State n →L[ℂ] State n :=
  LinearMap.toContinuousLinearMap
    { toFun := degree d
      map_add' := by
        intro v u
        unfold degree slice
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s _ => ?_
        split_ifs <;> simp only [inner_add_right,add_smul,add_zero]
      map_smul' := by
        intro c v
        unfold degree slice
        rw [Finset.smul_sum]
        refine sum_congr rfl fun s _ => ?_
        split_ifs <;> simp only [inner_smul_right,smul_smul,smul_zero,RingHom.id_apply] }

def Density.portion (x : Density n) (d : ℕ) : Density n where
  v U := degree d (x.v U)
  meas := (projection n d).continuous.comp_stronglyMeasurable x.meas
  int := (projection n d).integrable_comp x.int

theorem Density.project_forward (d : ℕ) :
    ((x.forward D w).portion d).v =ᵐ[linkMeasure m] ((x.portion d).forward D w).v := by
  filter_upwards [(x.integrand_int D w).prod_left_ae] with V e
  change Integrable (fun U => x.integrand D w U V) (linkMeasure n) at e
  change projection m d (∫ U, x.integrand D w U V ∂linkMeasure n) =
    ∫ U, (x.portion d).integrand D w U V ∂linkMeasure n
  rw [← (projection m d).integral_comp_comm e]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only [integrand,portion]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  exact congrArg (_ • ·) (D.by_degree U d (x.v U)).1

theorem Density.portion_norm (d : ℕ) :
    ∀ᵐ V ∂linkMeasure m, ‖((x.forward D w).portion d).v V‖ ≤
      (Real.sqrt D.r)^d * w.out (fun U => ‖(x.portion d).v U‖) V := by
  filter_upwards [x.project_forward D w d,((x.portion d).integrand_int D w).prod_left_ae,
    (joint_integrable w (x.portion d).meas.norm.measurable (x.portion d).int.norm).prod_left_ae]
    with V hv hi hj
  rw [hv,Bond.out,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hi.norm (hj.const_mul _) ?_)
  intro U
  change ‖(x.portion d).integrand D w U V‖ ≤ (Real.sqrt D.r)^d * (‖degree d (x.v U)‖ * w.read U V)
  rw [integrand,norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.pos U V),mul_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (D.by_degree U d (x.v U)).2 (w.pos _ _)

theorem Density.degree_cost (d : ℕ) :
    ((x.forward D w).portion d).cost ≤ (Real.sqrt D.r)^d * (x.portion d).cost := by
  refine (integral_mono_ae ((x.forward D w).portion d).int.norm
    ((out_integrable w (x.portion d).meas.norm.measurable (x.portion d).int.norm).const_mul _)
      (x.portion_norm D w d)).trans_eq ?_
  rw [integral_const_mul,out_mass w (x.portion d).meas.norm.measurable (x.portion d).int.norm]
  rfl

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Density.project_forward
#print axioms XuGap.MagneticGrid.Centered.Density.portion_norm
#print axioms XuGap.MagneticGrid.Centered.Density.degree_cost

/-!
# Exact finite-depth transfer on the grids of a fitted history
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot linkMeasure)
open Filter Topology MeasureTheory
variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable {t : PrimaryHistory} {σ : HistoryScale} (h : TaylorHistory t σ)
variable (z : HistoryBonds t)

def atStep (h : TaylorHistory t σ) (l : ℕ) (hl : l < t.depth) :
    Layer (t.side l) (t.side (l+1)) :=
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  Layer.cell _ _ σ.L ((h.estimates l hl).side.trans (mul_comm _ _))

theorem atStep_r (l : ℕ) (hl : l < t.depth) :
    (atStep h l hl).r = (σ.L:ℝ)⁻¹ := by
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  exact Layer.cell_r _ _ _ _

def Density.move (x : Density n) (e : n = m) : Density m := e ▸ x

omit [NeZero n] [NeZero m] in
theorem Density.move_read (x : Density n) (e : n = m) :
    (x.move e).read = changeGrid e.symm x.read := by
  subst m
  rfl

omit [NeZero n] [NeZero m] in
theorem Density.move_cost (x : Density n) (e : n = m) :
    (x.move e).cost = x.cost := by
  subst m
  rfl

def flow (h : TaylorHistory t σ) (z : HistoryBonds t) (first : t.side 0 = n) (x : Density n) :
    (l : ℕ) → l ≤ t.depth → Density (t.side l)
  | 0, _ => x.move first.symm
  | l+1, hl =>
    (flow h z first x l (Nat.le_of_succ_le hl)).forward (atStep h l hl) (z.bond l hl)

def result (h : TaylorHistory t σ) (z : HistoryBonds t) (first : t.side 0 = n)
    (side : t.side t.depth = m) (x : Density n) :=
  (flow h z first x t.depth le_rfl).move side

variable (first : t.side 0 = n) (side : t.side t.depth = m) (x : Density n)

omit [NeZero n] in
theorem flow_cost (l : ℕ) (hl : l ≤ t.depth) : (flow h z first x l hl).cost ≤ x.cost := by
  induction l with
  | zero => rw [flow,Density.move_cost]
  | succ l ih =>
    rw [flow]
    exact (Density.forward_cost _ _ _).trans (ih (Nat.le_of_succ_le hl))

omit [NeZero n] [NeZero m] in
theorem result_cost : (result h z first side x).cost ≤ x.cost := by
  rw [result,Density.move_cost]
  exact flow_cost _ _ _ _ _ _

omit [NeZero n] in
theorem flow_test (P : PatchTest (t.side t.depth)) (l : ℕ) (hl : l ≤ t.depth) :
    (z.tail P l hl).read (flow h z first x l hl).read =
    (z.tail P 0 (Nat.zero_le _)).read (changeGrid first x.read) := by
  induction l with
  | zero =>
    rw [flow,Density.move_read]
  | succ l ih =>
    rw [flow,Density.patch_forward,←z.tail_step P l hl]
    exact ih _

omit [NeZero n] [NeZero m] in
theorem result_test (P : PatchTest m) :
    P.read (result h z first side x).read =
    (z.tail (P.onGrid side) 0 (Nat.zero_le _)).read (changeGrid first x.read) := by
  have u := flow_test h z first x (P.onGrid side) t.depth le_rfl
  rw [z.tail_last,PatchTest.read_grid] at u
  rw [result,Density.move_read]
  exact u

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.atStep_r
#print axioms XuGap.MagneticGrid.Centered.Density.move_read
#print axioms XuGap.MagneticGrid.Centered.Density.move_cost
#print axioms XuGap.MagneticGrid.Centered.flow_cost
#print axioms XuGap.MagneticGrid.Centered.result_cost
#print axioms XuGap.MagneticGrid.Centered.flow_test
#print axioms XuGap.MagneticGrid.Centered.result_test

/-!
# History-wide contraction and both physical terminal columns on the same bonds
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot linkMeasure)
open Filter Topology MeasureTheory
variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable {t : PrimaryHistory} {σ : HistoryScale} (h : TaylorHistory t σ)
variable (z : HistoryBonds t)
variable (first : t.side 0 = n) (side : t.side t.depth = m) (x : Density n)

theorem Density.move_portion (e : n = m) (d : ℕ) :
    ((x.move e).portion d).cost = (x.portion d).cost := by
  subst m
  rfl

theorem flow_degree (d l : ℕ) (hl : l ≤ t.depth) :
    ((flow h z first x l hl).portion d).cost ≤
      ((Real.sqrt (σ.L:ℝ)⁻¹)^d)^l * (x.portion d).cost := by
  induction l with
  | zero =>
    rw [flow,Density.move_portion,pow_zero,one_mul]
  | succ l ih =>
    rw [flow,pow_succ',mul_assoc]
    refine (Density.degree_cost _ _ _ d).trans ?_
    rw [atStep_r]
    exact mul_le_mul_of_nonneg_left (ih _) (by positivity)

theorem result_degree (d : ℕ) :
    ((result h z first side x).portion d).cost ≤
      ((Real.sqrt (σ.L:ℝ)⁻¹)^d)^t.depth * (x.portion d).cost := by
  rw [result,Density.move_portion]
  exact flow_degree _ _ _ _ _ _ _

variable {S : MagneticScales} (b : Micro S)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable (f : t.side 0 = b.side) (e : t.side t.depth = S.n)

theorem terminal_column (u : Density b.side) (y : Column b)
    (eq : ∀ U, u.read U = Real.exp (-b.u) * y.density U) (P : PatchTest S.n) :
    P.read (result h z f e u).read = P.read (atTerminal (z.through f e) y) := by
  rw [result_test,z.mesh_equality f e y,funext eq]

theorem vacuum_terminal (P : PatchTest S.n) :
    P.read (result h z f e (vacuum b)).read = P.read (atTerminal (z.through f e) b.vac) :=
  terminal_column h z b f e _ _ (vacuum_read b) P

theorem mesh_terminal (a : 2 < k) (i j : FlatSite k) (P : PatchTest S.n) :
    P.read (result h z f e (mesh b i j)).read =
      P.read (atTerminal (z.through f e) (b.meshColumn a i j)) :=
  terminal_column h z b f e _ _ (mesh_read b a i j) P

theorem mesh_set (a : 2 < k) (i j : FlatSite k) (E : Set (Config S.n)) (q : MeasurableSet E) :
    (∫ U in E, (result h z f e (mesh b i j)).read U ∂linkMeasure S.n) =
    ∫ U in E, atTerminal (z.through f e) (b.meshColumn a i j) U ∂linkMeasure S.n := by
  simpa only [PatchTest.set_read] using mesh_terminal h z b f e a i j (PatchTest.onSet E q)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Density.move_portion
#print axioms XuGap.MagneticGrid.Centered.flow_degree
#print axioms XuGap.MagneticGrid.Centered.result_degree
#print axioms XuGap.MagneticGrid.Centered.terminal_column
#print axioms XuGap.MagneticGrid.Centered.vacuum_terminal
#print axioms XuGap.MagneticGrid.Centered.mesh_terminal
#print axioms XuGap.MagneticGrid.Centered.mesh_set
