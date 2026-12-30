import CompareExchange

/-!
# The four-box matrix carries both members of each pair with one real row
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
variable {x y f g u v w : Fields n}

def colorRow (A : Matrix (Slot m) (Slot n) ℂ) (i : RootColor m) (j : RootColor n) :=
  (A (i.1,0,i.2) (j.1,0,j.2)).re

def spinRows (A : Matrix (Slot m) (Slot n) ℂ) :=
  ∀ (i : RootColor m) (j : RootColor n) (s r : Fin 4),
    A (i.1,s,i.2) (j.1,r,j.2) = if s = r then (colorRow A i j:ℂ) else 0

theorem spinRows_of {A : Matrix (Slot m) (Slot n) ℂ}
    (h : ∀ (i : RootColor m) (j : RootColor n), ∃ p : ℝ, ∀ s r : Fin 4,
      A (i.1,s,i.2) (j.1,r,j.2) = if s = r then (p:ℂ) else 0) : spinRows A := by
  intro i j s r
  obtain ⟨p,hp⟩ := h i j
  simp [colorRow,hp]

theorem tiles_spin (E : Site n × Site m ≃ Site (n*m))
    (P : Site n → Site m → XuGap.ActualFiniteSU2OverlapU01.SU2) (w : ℝ) :
    spinRows (tiles E P w) := by
  apply spinRows_of
  intro i j
  by_cases h : i.1 = (E.symm j.1).1
  · refine ⟨w * XuGap.ActualFiniteSU2OverlapU01.adjColor
      (P (E.symm j.1).1 (E.symm j.1).2) i.2 j.2,fun s r => ?_⟩
    simp [tiles,h,XuGap.ActualU1AdjointAlgebraU01.adMatrix]
  exact ⟨0,fun s r => by simp [tiles,h]⟩

theorem mean_spin {ι : Type} [Fintype ι] (A : ι → Matrix (Slot m) (Slot n) ℂ)
    (h : ∀ i, spinRows (A i)) : spinRows (meanRows A) := by
  apply spinRows_of
  intro i j
  refine ⟨(Fintype.card ι:ℝ)⁻¹ * ∑ q, colorRow (A q) i j,fun s r => ?_⟩
  simp only [meanRows,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  simp_rw [fun q => h q i j s r]
  by_cases hs : s = r <;> simp [hs]

theorem smooth_spin [NeZero n] [NeZero m] (z : ℝ) (U : Config (n*m)) :
    spinRows (smoothRows n m z U) := mean_spin _ (fun _ => tiles_spin _ _ _)

theorem layer_spin [NeZero n] [NeZero m] [NeZero k]
    (side : n = m*k) (z : ℝ) (p : Real.exp z ≤ k) (U : Config n) :
    spinRows ((Layer.smooth n m k side z p).S U) := by
  subst n
  exact smooth_spin z U

theorem Schedule.spin {t : PrimaryHistory} {σ : HistoryScale}
    (z : Schedule t σ) (h : TaylorHistory t σ) (i : ℕ) (hi : i < t.depth)
    (U : Config (t.side i)) : spinRows ((z.layer h i hi).S U) := by
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  unfold layer
  exact layer_spin _ _ _ _

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.spinRows_of
#print axioms XuGap.MagneticGrid.Centered.tiles_spin
#print axioms XuGap.MagneticGrid.Centered.mean_spin
#print axioms XuGap.MagneticGrid.Centered.smooth_spin
#print axioms XuGap.MagneticGrid.Centered.layer_spin
#print axioms XuGap.MagneticGrid.Centered.Schedule.spin

/-!
# Raw paired creation pulls through the actual centered exterior map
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
variable {x y f g u v w : Fields n}

def waveField (p : RootColor n → ℝ) (s : Fin 4) :=
  ∑ i, (p i : ℂ) • fieldUnit i s

def waveX (p : RootColor n → ℝ) (s : Fin 4) (a : State n) :=
  ∑ i, (p i : ℂ) • X (i.1,s,i.2) a

def carry (A : Matrix (Slot m) (Slot n) ℂ) (p : RootColor m → ℝ) (j : RootColor n) :=
  ∑ i, p i * colorRow A i j

theorem wave_partner (p : RootColor n → ℝ) :
    gridJ physicalJ (waveField p 0) = waveField p 1 := by
  let j : Fields n →+ Fields n :=
    ⟨⟨gridJ physicalJ,by simpa using partner_smul 0 (0:Fields n)⟩,partner_add⟩
  change j (∑ i, (p i:ℂ) • fieldUnit i 0) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => by
    change gridJ physicalJ _ = _
    rw [partner_smul,Complex.conj_ofReal,unit_pair]

theorem wave_insert (p : RootColor n → ℝ) (s : Fin 4) (a : State n) :
    insertField (waveField p s) a = ∑ i, (p i:ℂ) • insertField (fieldUnit i s) a := by
  let h : Fields n →ₗ[ℂ] State n := {
    toFun := fun v => insertField v a
    map_add' := fun u v => insert_add u v a
    map_smul' := fun c v => insert_scale c v a }
  change h (∑ i, (p i:ℂ) • fieldUnit i s) = _
  simp only [map_sum,map_smul]
  rfl

theorem wave_pair (p : RootColor n → ℝ) (a : State n) :
    createPair (waveField p 0) a = -waveX p 1 (waveX p 0 a) := by
  rw [createPair,wave_partner,wave_insert,wave_insert]
  have h (i : RootColor n) (v : State n) :
      X (i.1,1,i.2) v = -insertField (fieldUnit i 0) v := by
    change insertField (-fieldUnit i 0) v = _
    rw [←neg_one_smul ℂ,insert_scale,neg_one_smul]
  have r (i : RootColor n) (v : State n) :
      X (i.1,0,i.2) v = insertField (fieldUnit i 1) v := rfl
  simp only [waveX,h,r,smul_neg,Finset.sum_neg_distrib,neg_neg]

theorem spin_eval {A : Matrix (Slot m) (Slot n) ℂ} (e : spinRows A)
    (i : RootColor m) (s : Fin 4) (v : State n) :
    row X (A (i.1,s,i.2)) v = waveX (colorRow A i) s v := by
  rw [row_eval,waveX]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp_rw [fun r => e i (j,l) s r]
  simp [ite_smul]

variable [NeZero n] [NeZero m]

theorem wave_pull (D : Layer n m) (U : Config n) (e : spinRows (D.S U))
    (p : RootColor m → ℝ) (s : Fin 4) (a : State n) :
    waveX p s (D.act U a) = D.act U (waveX (carry (D.S U) p) s a) := by
  have l (i : RootColor m) :
      X (i.1,s,i.2) (D.act U a) = D.act U (waveX (colorRow (D.S U) i) s a) := by
    rw [←spin_eval e]
    exact block_X (physical n) (physical m) (physical_size m) (D.S U) _ a
  unfold waveX
  simp_rw [l,←map_smul,←map_sum]
  apply congrArg
  simp only [waveX,carry,Complex.ofReal_sum,Complex.ofReal_mul,sum_smul,smul_sum,smul_smul]
  rw [sum_comm]
  simp only [map_sum,map_smul]

theorem pair_pull (D : Layer n m) (U : Config n) (e : spinRows (D.S U))
    (p : RootColor m → ℝ) (a : State n) :
    createPair (waveField p 0) (D.act U a) =
      D.act U (createPair (waveField (carry (D.S U) p) 0) a) := by
  rw [wave_pair,wave_pair,wave_pull D U e,wave_pull D U e,map_neg]

def signal (p q : RootColor n → ℝ) (a : State n) :=
  response (plusKet n) a (waveField p 0) (waveField q 0)

theorem signal_pull (D : Layer n m) (U : Config n) (e : spinRows (D.S U))
    (p q : RootColor m → ℝ) (a : State n) :
    signal p q (D.act U a) = signal (carry (D.S U) p) (carry (D.S U) q) a := by
  unfold signal response
  rw [pair_pull D U e,pair_pull D U e,D.vacuum]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.wave_partner
#print axioms XuGap.MagneticGrid.Centered.wave_insert
#print axioms XuGap.MagneticGrid.Centered.wave_pair
#print axioms XuGap.MagneticGrid.Centered.spin_eval
#print axioms XuGap.MagneticGrid.Centered.wave_pull
#print axioms XuGap.MagneticGrid.Centered.pair_pull
#print axioms XuGap.MagneticGrid.Centered.signal_pull

/-!
# A positive error functional on the same sequence of link draws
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
variable {x y f g u v w : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
attribute [local instance] Choices.finite
variable [NeZero n] [NeZero m]

theorem real_sum_le {ι : Type} (s : Finset ι) (g : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, g i) ≤ ∑ i ∈ s, ENNReal.ofReal (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

theorem real_int_le {α : Type} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (h : Integrable g μ) :
    ENNReal.ofReal (∫ U, g U ∂μ) ≤ ∫⁻ U, ENNReal.ofReal (g U) ∂μ := by
  have a := h.pos_part
  refine (ENNReal.ofReal_le_ofReal (integral_mono h a (fun U => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal a (Eventually.of_forall fun U => le_max_right _ _)]
  refine lintegral_mono fun U => ?_
  change ENNReal.ofReal (max (g U) 0) ≤ _
  rcases le_total (g U) 0 with u|u
  · simp [max_eq_right u]
  simp [max_eq_left u]

def detector (p q : RootColor n → ℝ) : State n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := signal p q
    map_add' := fun u v => by
      simp only [signal,response,createPair,map_add,inner_add_right,Complex.add_re]
    map_smul' := fun c v => by
      simp only [signal,response,createPair,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,
        inner_smul_right,RingHom.id_apply,smul_eq_mul]
      exact Complex.re_ofReal_mul _ _ }

def emptyDetector (n : ℕ) [NeZero n] : State n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => (⟪plusKet n,a⟫_ℂ).re
    map_add' := fun u v => by rw [inner_add_right,Complex.add_re]
    map_smul' := fun c v => by
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right]
      exact Complex.re_ofReal_mul _ _ }

abbrev Loss (n : ℕ) := (RootColor n → ℝ) → (RootColor n → ℝ) → Config n → ℝ≥0∞

def paid (x y : Density n) (c : ℝ) (E : Loss n) :=
  ∀ p q U, ENNReal.ofReal (signal p q (x.v U) - c * y.read U) ≤ E p q U

def Draw.spend (d : Draw n m) (D : Layer n m) (E : Loss n) : Loss m :=
  fun p q V => ∫⁻ U, ∑ t : d.P.label, ENNReal.ofReal (d.mass t U V) *
    E (carry (D.S (d.input t (U,V))) p) (carry (D.S (d.input t (U,V))) q) U ∂linkMeasure n

variable {x₀ y₀ : Density n} {E : Loss n} {c : ℝ}
variable (d : Draw n m) (D : Layer n m)

theorem Draw.spent (e : ∀ U, spinRows (D.S U)) (h : paid x₀ y₀ c E) :
    paid (d.forward D x₀) (d.forward D y₀) c (d.spend D E) := by
  intro p q V
  change ENNReal.ofReal (detector p q (∫ U, d.sum D x₀ U V ∂linkMeasure n) -
    c * emptyDetector m (∫ U, d.sum D y₀ U V ∂linkMeasure n)) ≤ _
  have a := d.at_held D x₀ V
  have b := d.at_held D y₀ V
  have ai := (detector p q).integrable_comp a
  have bi := (emptyDetector m).integrable_comp b
  rw [←(detector p q).integral_comp_comm a,←(emptyDetector m).integral_comp_comm b,
    ←integral_const_mul,←integral_sub ai (bi.const_mul c)]
  refine (real_int_le (ai.sub (bi.const_mul c))).trans (lintegral_mono fun U => ?_)
  simp only [Pi.sub_apply,Function.comp_apply,Draw.sum,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  refine (real_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  let R := d.input t (U,V)
  change ENNReal.ofReal (d.mass t U V * signal p q (D.act R (x₀.v U)) -
    c * (d.mass t U V * (⟪plusKet m,D.act R (y₀.v U)⟫_ℂ).re)) ≤ _
  rw [signal_pull D R (e R),D.vacuum,mul_left_comm c,←mul_sub,
    ENNReal.ofReal_mul (d.mass_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (h _ _ U) bot_le

omit [NeZero n] [NeZero m] in
theorem Draw.spend_mono {E F : Loss n} (h : E ≤ F) : d.spend D E ≤ d.spend D F := by
  intro p q V
  exact lintegral_mono fun U => sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h _ _ U) bot_le

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.real_sum_le
#print axioms XuGap.MagneticGrid.Centered.real_int_le
#print axioms XuGap.MagneticGrid.Centered.Draw.spent
#print axioms XuGap.MagneticGrid.Centered.Draw.spend_mono
