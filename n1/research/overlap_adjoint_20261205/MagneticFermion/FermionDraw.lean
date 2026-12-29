import FermionSmooth
import FermionNoise
import FermionIntegrated

/-!
# A single shared tag for the noise law and the complete exterior substitution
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

attribute [local instance] Choices.finite

structure Draw (n m : ℕ) where
  P : Choices n m
  y : ℝ
  hy : 0 ≤ y
  input : P.label → Config n × Config m → Config n
  meas : ∀ t, Measurable (input t)

def Draw.identity (P : Choices n m) (y : ℝ) (hy : 0 ≤ y) : Draw n m :=
  ⟨P,y,hy,fun _ => Prod.fst,fun _ => measurable_fst⟩

def Draw.bond (d : Draw n m) := d.P.bond d.hy

def Draw.mass (d : Draw n m) (t : d.P.label) (U : Config n) (V : Config m) :=
  d.P.prob U t * originalNativeBondProduct944 m d.y (d.P.predict U t) V

variable (d : Draw n m) (D : Layer n m) (x : Density n)

omit [NeZero n] [NeZero m] in
theorem Draw.mass_pos (t : d.P.label) (U : Config n) (V : Config m) :
    0 ≤ d.mass t U V :=
  mul_nonneg (d.P.pos U t) ((mul_pos (fraction_pos _ _) (ceiling_pos d.hy _)).le.trans
    (product_range d.hy _ _).1)

omit [NeZero n] [NeZero m] in
theorem Draw.mass_meas (t : d.P.label) : Measurable (Function.uncurry (d.mass t)) := by
  refine ((d.P.weight_meas t).comp measurable_fst).mul ?_
  apply Finset.measurable_prod
  intro i _
  exact originalNativeBondDensityMeasurable944 d.y _ _
    ((d.P.link_meas t i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)

def Draw.sum (d : Draw n m) (D : Layer n m) (x : Density n)
    (U : Config n) (V : Config m) : State m :=
  ∑ t : d.P.label, d.mass t U V • D.act (d.input t (U,V)) (x.v U)

theorem apply_moving {α β : Type} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    [TopologicalSpace.PseudoMetrizableSpace β]
    (A : β → H →ₗ[ℂ] K) (c : Continuous (fun z : β × H => A z.1 z.2))
    (f : α → β) (g : α → H) (hf : Measurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun z => A (f z) (g z)) :=
  c.comp_stronglyMeasurable (hf.stronglyMeasurable.prodMk hg)

theorem Draw.acted (t : d.P.label) :
    StronglyMeasurable (fun z : Config n × Config m => D.act (d.input t z) (x.v z.1)) := by
  have u : StronglyMeasurable (fun z : Config n × Config m => x.v z.1) :=
    x.meas.comp_measurable measurable_fst
  exact apply_moving D.act D.joint (d.input t) _ (d.meas t) u

theorem Draw.sum_meas : StronglyMeasurable (Function.uncurry (d.sum D x)) := by
  let f := fun (t : d.P.label) (z : Config n × Config m) =>
    d.mass t z.1 z.2 • D.act (d.input t z) (x.v z.1)
  have a (t : d.P.label) : StronglyMeasurable (f t) :=
    (d.mass_meas t).stronglyMeasurable.smul (d.acted D x t)
  exact Finset.stronglyMeasurable_sum (f:=f) univ fun t _ => a t

theorem Draw.sum_bound (U : Config n) (V : Config m) :
    ‖d.sum D x U V‖ ≤ ‖x.v U‖ * d.bond.read U V := by
  change ‖∑ t : d.P.label, d.mass t U V • D.act (d.input t (U,V)) (x.v U)‖ ≤
    ‖x.v U‖ * ∑ t, d.mass t U V
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun t _ => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (d.mass_pos _ _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (D.contract _ _) (d.mass_pos _ _ _)

theorem Draw.sum_int :
    Integrable (Function.uncurry (d.sum D x)) ((linkMeasure n).prod (linkMeasure m)) :=
  (joint_integrable d.bond x.meas.norm.measurable x.int.norm).mono'
    (d.sum_meas D x).aestronglyMeasurable (Eventually.of_forall fun p => d.sum_bound D x p.1 p.2)

theorem Draw.at_held (V : Config m) : Integrable (fun U => d.sum D x U V) (linkMeasure n) :=
  (d.P.held_int d.hy x.int.norm V).mono'
    ((d.sum_meas D x).comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun U => d.sum_bound D x U V)

def Draw.forward (d : Draw n m) (D : Layer n m) (x : Density n) : Density m where
  v V := ∫ U, d.sum D x U V ∂linkMeasure n
  meas := (d.sum_meas D x).integral_prod_left
  int := (d.sum_int D x).integral_prod_right

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Draw.mass_pos
#print axioms XuGap.MagneticGrid.Centered.Draw.mass_meas
#print axioms XuGap.MagneticGrid.Centered.apply_moving
#print axioms XuGap.MagneticGrid.Centered.Draw.acted
#print axioms XuGap.MagneticGrid.Centered.Draw.sum_meas
#print axioms XuGap.MagneticGrid.Centered.Draw.sum_bound
#print axioms XuGap.MagneticGrid.Centered.Draw.sum_int
#print axioms XuGap.MagneticGrid.Centered.Draw.at_held

/-!
# Exact held readings at every coarse field before taking any physical limit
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

attribute [local instance] Choices.finite

variable (d : Draw n m) (D : Layer n m) (x : Density n) (V : Config m)

theorem Draw.entry (l : List (Slot m)) :
    ⟪ket Y (plusKet m) l,(d.forward D x).v V⟫_ℂ =
      ∫ U, ∑ t : d.P.label, (d.mass t U V:ℂ) *
        ⟪ket (fun j => LinearMap.adjoint (row X (D.S (d.input t (U,V)) j)))
          (plusKet n) l,x.v U⟫_ℂ ∂linkMeasure n := by
  change ⟪ket Y (plusKet m) l,∫ U, d.sum D x U V ∂linkMeasure n⟫_ℂ = _
  rw [←integral_inner (d.at_held D x V)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [Function.comp_apply,Draw.sum,inner_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,D.all_rows]
  rfl

theorem Draw.read : (d.forward D x).read = d.bond.out x.read := by
  ext V
  have a := d.at_held D x V
  have h : Integrable (fun U => ⟪plusKet m,d.sum D x U V⟫_ℂ) (linkMeasure n) :=
    (innerSL ℂ (plusKet m)).integrable_comp a
  change (⟪plusKet m,∫ U, d.sum D x U V ∂linkMeasure n⟫_ℂ).re = _
  rw [←integral_inner a,←RCLike.re_to_complex,←integral_re h]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (⟪plusKet m,d.sum D x U V⟫_ℂ).re = x.read U * ∑ t, d.mass t U V
  rw [Draw.sum,inner_sum,Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,D.vacuum]
  change ((d.mass t U V:ℂ) * ⟪plusKet n,x.v U⟫_ℂ).re = _
  rw [Complex.re_ofReal_mul,mul_comm]
  rfl

theorem Draw.output :
    ‖(d.forward D x).v V‖ ≤ d.bond.out (fun U => ‖x.v U‖) V :=
  (norm_integral_le_integral_norm _).trans (integral_mono (d.at_held D x V).norm
    (d.P.held_int d.hy x.int.norm V) (fun U => d.sum_bound D x U V))

theorem Draw.cost : (d.forward D x).cost ≤ x.cost := by
  refine (integral_mono (d.forward D x).int.norm
    (out_integrable d.bond x.meas.norm.measurable x.int.norm) (d.output D x)).trans_eq ?_
  exact out_mass d.bond x.meas.norm.measurable x.int.norm

theorem Draw.project (l : ℕ) :
    ((d.forward D x).portion l).v V = (d.forward D (x.portion l)).v V := by
  change projection m l (∫ U, d.sum D x U V ∂linkMeasure n) =
    ∫ U, d.sum D (x.portion l) U V ∂linkMeasure n
  rw [← (projection m l).integral_comp_comm (d.at_held D x V)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [Function.comp_apply,Draw.sum,map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  exact congrArg (_ • ·) (D.by_degree _ _ _).1

theorem Draw.degree_bound (l : ℕ) :
    ‖((d.forward D x).portion l).v V‖ ≤ (Real.sqrt D.r)^l *
      d.bond.out (fun U => ‖(x.portion l).v U‖) V := by
  rw [d.project D x V l,Bond.out,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (d.at_held D (x.portion l) V).norm
    ((d.P.held_int d.hy (x.portion l).int.norm V).const_mul _) ?_)
  intro U
  change ‖d.sum D (x.portion l) U V‖ ≤ (Real.sqrt D.r)^l *
    (‖degree l (x.v U)‖ * ∑ t, d.mass t U V)
  rw [Draw.sum,←mul_assoc,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (d.mass_pos _ _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (D.by_degree _ _ _).2 (d.mass_pos _ _ _)

theorem Draw.degree_cost (l : ℕ) :
    ((d.forward D x).portion l).cost ≤ (Real.sqrt D.r)^l * (x.portion l).cost := by
  refine (integral_mono ((d.forward D x).portion l).int.norm
    ((out_integrable d.bond (x.portion l).meas.norm.measurable (x.portion l).int.norm).const_mul _)
      (fun V => d.degree_bound D x V l)).trans_eq ?_
  rw [integral_const_mul,out_mass d.bond (x.portion l).meas.norm.measurable (x.portion l).int.norm]
  rfl

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Draw.entry
#print axioms XuGap.MagneticGrid.Centered.Draw.read
#print axioms XuGap.MagneticGrid.Centered.Draw.output
#print axioms XuGap.MagneticGrid.Centered.Draw.cost
#print axioms XuGap.MagneticGrid.Centered.Draw.project
#print axioms XuGap.MagneticGrid.Centered.Draw.degree_bound
#print axioms XuGap.MagneticGrid.Centered.Draw.degree_cost

/-!
# A single history for all tags, complete fermion words and the two original readings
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

attribute [local instance] Choices.finite

variable {t : PrimaryHistory} {σ : HistoryScale}

structure Schedule (t : PrimaryHistory) (σ : HistoryScale) where
  draw : ∀ i, i < t.depth → Draw (t.side i) (t.side (i+1))
  wave : ℕ → ℝ
  cap : ∀ i, i < t.depth → Real.exp (wave i) ≤ σ.L

def Schedule.bonds (z : Schedule t σ) : HistoryBonds t :=
  ⟨fun i hl => (z.draw i hl).bond⟩

def Schedule.layer (z : Schedule t σ) (h : TaylorHistory t σ) (i : ℕ) (hl : i < t.depth) :
    Layer (t.side i) (t.side (i+1)) :=
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  Layer.smooth _ _ σ.L ((h.estimates i hl).side.trans (mul_comm _ _)) (z.wave i) (z.cap i hl)

variable (z : Schedule t σ) (h : TaylorHistory t σ)

theorem Schedule.layer_r (i : ℕ) (hl : i < t.depth) :
    (z.layer h i hl).r = Real.exp (z.wave i) / σ.L := by
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  exact Layer.smooth_r _ _ _ _ _ _

variable (first : t.side 0 = n) (side : t.side t.depth = m) (x : Density n)

def Schedule.flow (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (x : Density n) :
    (l : ℕ) → l ≤ t.depth → Density (t.side l)
  | 0, _ => x.move first.symm
  | i+1, hl =>
    (z.draw i hl).forward (z.layer h i hl) (z.flow h first x i (Nat.le_of_succ_le hl))

def Schedule.result (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = m) (x : Density n) :=
  (z.flow h first x t.depth le_rfl).move side

omit [NeZero n] in
theorem Schedule.read_at (l : ℕ) (hl : l ≤ t.depth) :
    (z.flow h first x l hl).read = (z.bonds.chain first l hl).out x.read := by
  induction l with
  | zero =>
    rw [flow,Density.move_read,z.bonds.start]
  | succ i ih =>
    rw [flow,Draw.read,ih,HistoryBonds.chain,Chain.out]
    rfl

omit [NeZero n] [NeZero m] in
theorem Schedule.read :
    (z.result h first side x).read = (z.bonds.through first side).out x.read := by
  rw [result,Density.move_read,z.read_at,z.bonds.end_grid]

omit [NeZero n] [NeZero m] in
theorem Schedule.cost : (z.result h first side x).cost ≤ x.cost := by
  rw [result,Density.move_cost]
  suffices ∀ l, ∀ hl : l ≤ t.depth, (z.flow h first x l hl).cost ≤ x.cost from this _ _
  intro l hl
  induction l with
  | zero => rw [flow,Density.move_cost]
  | succ i ih =>
    rw [flow]
    exact (Draw.cost _ _ _).trans (ih _)

theorem Schedule.by_degree (d : ℕ) (l : ℕ) (hl : l ≤ t.depth) :
    ((z.flow h first x l hl).portion d).cost ≤
      (∏ i ∈ range l, (Real.sqrt (Real.exp (z.wave i) / σ.L))^d) * (x.portion d).cost := by
  induction l with
  | zero =>
    rw [flow,Density.move_portion,range_zero,prod_empty,one_mul]
  | succ i ih =>
    rw [flow,prod_range_succ,mul_comm (∏ i ∈ range _, _),mul_assoc]
    refine (Draw.degree_cost _ _ _ d).trans ?_
    rw [z.layer_r]
    exact mul_le_mul_of_nonneg_left (ih _) (by positivity)

theorem Schedule.degree_cost (d : ℕ) :
    ((z.result h first side x).portion d).cost ≤
      (∏ i ∈ range t.depth, (Real.sqrt (Real.exp (z.wave i) / σ.L))^d) * (x.portion d).cost := by
  rw [result,Density.move_portion]
  exact z.by_degree _ _ _ _ _ _

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.layer_r
#print axioms XuGap.MagneticGrid.Centered.Schedule.read_at
#print axioms XuGap.MagneticGrid.Centered.Schedule.read
#print axioms XuGap.MagneticGrid.Centered.Schedule.cost
#print axioms XuGap.MagneticGrid.Centered.Schedule.by_degree
#print axioms XuGap.MagneticGrid.Centered.Schedule.degree_cost
