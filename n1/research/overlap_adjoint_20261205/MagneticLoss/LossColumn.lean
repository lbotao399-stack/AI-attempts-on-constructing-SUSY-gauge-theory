import ApartSector

/-!
# Pulling both complex components of an arbitrary plus field through the same actual draw
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
variable {A : Matrix (Slot m) (Slot n) ℂ} {r d : ℝ}
def asColumn (A : Matrix (Slot n) (Slot m) ℂ) : Fields m →ₗ[ℂ] Fields n :=
  (flatten n).symm.toLinearMap.comp (A.mulVecLin.comp (flatten m).toLinearMap)

def onKet (a : State n) : Fields n →ₗ[ℂ] State n where
  toFun v := insertField v a
  map_add' x y := insert_add x y a
  map_smul' c x := insert_scale c x a

theorem spinRows.unit (h : spinRows A) (i : RootColor m) (s : Fin 4) :
    asColumn Aᴴ (fieldUnit i s) = waveField (colorRow A i) s := by
  change actColumn Aᴴ (fieldUnit i s) = _
  rw [←point_field,h.column]
  have g : carry A (pointRow i) = colorRow A i := by
    funext j
    simp [carry,pointRow,ite_mul]
  rw [g]

theorem spinRows.partner (h : spinRows A) (x : Fields m) (p : x ∈ physicalPlus m) :
    gridJ physicalJ (asColumn Aᴴ x) = asColumn Aᴴ (gridJ physicalJ x) := by
  let j (k : ℕ) : Fields k →+ Fields k :=
    ⟨⟨gridJ physicalJ,by simpa using partner_smul 0 (0:Fields k)⟩,partner_add⟩
  have a (v : Fields n) : gridJ physicalJ (gridJ physicalJ v) = -v := field_square v
  have b (i : RootColor m) : gridJ physicalJ (fieldUnit i 1) = -fieldUnit i 0 := by
    rw [←unit_pair,field_square]
  have c (i : RootColor m) : gridJ physicalJ (waveField (colorRow A i) 1) =
      -waveField (colorRow A i) 0 := by rw [←wave_partner,a]
  rw [recover_spin x p]
  have sumJ (k : ℕ) (f : RootColor m → Fields k) :
      gridJ physicalJ (∑ i, f i) = ∑ i, gridJ physicalJ (f i) := map_sum (j k) f univ
  simp only [map_sum,map_add,map_smul,sumJ,partner_add,partner_smul,
    unit_pair,b,h.unit,wave_partner,c,map_neg]

theorem wave_one (p : RootColor n → ℝ) (a : State n) :
    onKet a (waveField p 0) = -waveX p 1 a ∧ onKet a (waveField p 1) = waveX p 0 a := by
  have h (i : RootColor n) (v : State n) :
      X (i.1,1,i.2) v = -insertField (fieldUnit i 0) v := by
    change insertField (-fieldUnit i 0) v = _
    rw [←neg_one_smul ℂ,insert_scale,neg_one_smul]
  have g (i : RootColor n) (v : State n) :
      X (i.1,0,i.2) v = insertField (fieldUnit i 1) v := rfl
  change insertField _ _ = _ ∧ insertField _ _ = _
  simp only [wave_insert,waveX,h,g,smul_neg,Finset.sum_neg_distrib,neg_neg,and_self]

theorem onKet.step [NeZero n] [NeZero m] (D : Layer n m) (U : Config n) (h : spinRows (D.S U))
    (x : Fields m) (p : x ∈ physicalPlus m) (a : State n) :
    onKet (D.act U a) x = D.act U (onKet a (asColumn (D.S U)ᴴ x)) := by
  have e (i : RootColor m) :
      onKet (D.act U a) (fieldUnit i 0) =
        D.act U (onKet a (asColumn (D.S U)ᴴ (fieldUnit i 0))) ∧
      onKet (D.act U a) (fieldUnit i 1) =
        D.act U (onKet a (asColumn (D.S U)ᴴ (fieldUnit i 1))) := by
    simp only [←point_field (n:=m), (wave_one _ _).1,(wave_one _ _).2,wave_pull D U h,←map_neg]
    change _ = D.act U (onKet a (actColumn _ _)) ∧ _ = D.act U (onKet a (actColumn _ _))
    rw [h.column,h.column,(wave_one _ _).1,(wave_one _ _).2]
    exact ⟨rfl,rfl⟩
  rw [recover_spin x p]
  simp only [map_sum,map_add,map_smul,fun i => (e i).1,fun i => (e i).2]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.spinRows.unit
#print axioms XuGap.MagneticGrid.Centered.spinRows.partner
#print axioms XuGap.MagneticGrid.Centered.wave_one
#print axioms XuGap.MagneticGrid.Centered.onKet.step

/-!
# The exact paired positivity cone is preserved at every fixed output configuration
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure; infer_instance
def pairCone (a : State n) := ∀ x y : Fields n, x ∈ physicalPlus n → y ∈ physicalPlus n →
  0 ≤ response (plusKet n) a x y

def pairProbe (x y : Fields n) : State n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun a := response (plusKet n) a x y
    map_add' := fun a b => by simp only [response,createPair,map_add,inner_add_right,Complex.add_re]
    map_smul' := fun r a => by
      simp only [response,createPair,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,inner_smul_right,
        RingHom.id_apply,smul_eq_mul]
      exact Complex.re_ofReal_mul _ _ }

variable [NeZero n] [NeZero m] {d : Draw n m} {D : Layer n m}

theorem pull_pair_complex (U : Config n) (h : spinRows (D.S U))
    (x : Fields m) (p : x ∈ physicalPlus m) (a : State n) :
    createPair x (D.act U a) = D.act U (createPair (asColumn (D.S U)ᴴ x) a) := by
  have step (y : Fields m) (q : y ∈ physicalPlus m) (b : State n) :
      insertField y (D.act U b) = D.act U (insertField (asColumn (D.S U)ᴴ y) b) :=
    onKet.step D U h y q b
  rw [createPair,createPair,step _ (pair_plus x p),step x p,h.partner x p]

theorem pairProbe.pull (U : Config n) (h : spinRows (D.S U)) (x y : Fields m)
    (p : x ∈ physicalPlus m) (q : y ∈ physicalPlus m) (a : State n) :
    pairProbe x y (D.act U a) =
      pairProbe (asColumn (D.S U)ᴴ x) (asColumn (D.S U)ᴴ y) a := by
  change response _ _ _ _ = response _ _ _ _
  rw [response,response,pull_pair_complex U h _ q,pull_pair_complex U h _ p,D.vacuum]

theorem pairCone.forward (d : Draw n m) (D : Layer n m)
    (h : ∀ U, spinRows (D.S U)) {ρ : ℝ} (p : ∀ U, inRange (D.S U) ρ)
    {a : Density n} (j : ∀ U, pairCone (a.v U)) (V : Config m) :
    pairCone ((d.forward D a).v V) := by
  intro x y hx hy
  change 0 ≤ pairProbe x y (∫ U, d.sum D a U V ∂linkMeasure n)
  rw [← (pairProbe x y).integral_comp_comm (d.at_held D a V)]
  apply integral_nonneg
  intro U
  simp only [Draw.sum,map_sum,map_smul,smul_eq_mul]
  refine sum_nonneg fun t _ => mul_nonneg (d.mass_pos _ _ _) ?_
  rw [pairProbe.pull _ (h _) _ _ hx hy]
  exact j U _ _ ((p _).plus hx) ((p _).plus hy)

variable {S : MagneticScales}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

theorem vacuum_cone (b : Micro S) (U : Config b.side) : pairCone ((vacuum b).v U) := by
  intro x y _ _
  change 0 ≤ response (plusKet b.side)
    ((Real.exp (-b.u) : ℂ) • (twistedGauge b.β U:ℂ) • fineKet U) x y
  obtain ⟨_,a,ha⟩ := plus_choice b.side
  obtain ⟨_,v,hv⟩ := fine_choice U
  rw [ha,hv]
  simp only [response,createPair,map_smul,inner_smul_right,Complex.re_ofReal_mul]
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (gauge_positive _ _) (response_nn a v x y))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.pull_pair_complex
#print axioms XuGap.MagneticGrid.Centered.pairProbe.pull
#print axioms XuGap.MagneticGrid.Centered.pairCone.forward
#print axioms XuGap.MagneticGrid.Centered.vacuum_cone
