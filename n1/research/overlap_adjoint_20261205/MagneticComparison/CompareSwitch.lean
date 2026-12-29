import CompareSignal
import CompareAverage

/-!
# Localized comparisons from a spatial support and a bound in the original field norm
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

theorem recover_spin (x : Fields n) (p : x ∈ physicalPlus n) :
    x = ∑ i : RootColor n, (x i.1 i.2 0 • fieldUnit i 0 + x i.1 i.2 1 • fieldUnit i 1) := by
  apply (flatten n).injective
  funext t
  obtain ⟨y,l,k⟩ := t
  simp only [map_sum,map_add,map_smul,fieldUnit,LinearEquiv.apply_symm_apply,
    Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single (y,k)]
  · change x y k l = _
    have e := (physicalPlus_iff x).mp p y k
    fin_cases l <;> simp [Pi.single_apply,e.1,e.2]
  · intro j _ hj
    have h (a : Fin 4) : (y,l,k) ≠ (j.1,a,j.2) := by
      intro w
      exact hj (Prod.ext (congrArg Prod.fst w).symm (congrArg (fun z => z.2.2) w).symm)
    simp [Pi.single_eq_of_ne (h _)]
  · simp

theorem spin_sq (x : Fields n) (p : x ∈ physicalPlus n) :
    (∑ i : RootColor n, (‖x i.1 i.2 0‖^2 + ‖x i.1 i.2 1‖^2)) = ‖x‖^2 := by
  rw [flatten_norm_sq]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have e := (physicalPlus_iff x).mp p y k
  change _ = ∑ s : Fin 4, ‖x y k s‖^2
  simp [Fin.sum_univ_four,e.1,e.2]

theorem localized.of_norm {f : Site n → ℝ} {c t : ℝ} (ht : 0 < t)
    (p : x ∈ physicalPlus n) (sup : ∀ y, f y < t → x y = 0)
    (cap : ‖x‖^2 ≤ c*t) : localized f c x := by
  have z := localized.of_support (φ:=f) (C:=c) (a:=fun i => x i.1 i.2 0)
    (b:=fun i => x i.1 i.2 1) ht (fun i h => by simp [sup _ h]) ((spin_sq x p).trans_le cap)
  rwa [←recover_spin x p] at z

theorem wave_slot (p : RootColor n → ℝ) (y : Site n) (j : Fin 3) (s t : Fin 4) :
    waveField p s y j t = if t = s then (p (y,j):ℂ) else 0 := by
  change flatten n (waveField p s) (y,t,j) = _
  simp only [waveField,map_sum,map_smul,fieldUnit,LinearEquiv.apply_symm_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single (y,j)]
  · simp [Pi.single_apply]
  · intro i _ hi
    have h : (y,t,j) ≠ (i.1,s,i.2) := by
      intro w
      exact hi (Prod.ext (congrArg Prod.fst w).symm (congrArg (fun z => z.2.2) w).symm)
    simp [Pi.single_eq_of_ne h]
  · simp

theorem wave_plus (p : RootColor n → ℝ) : waveField p 0 ∈ physicalPlus n := by
  rw [physicalPlus_iff]
  exact fun x j => by simp [wave_slot]

theorem wave_sq (p : RootColor n → ℝ) :
    ‖waveField p 0‖^2 = ∑ i, p i ^ 2 := by
  rw [←spin_sq _ (wave_plus p)]
  simp [wave_slot,Real.norm_eq_abs,sq_abs]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.recover_spin
#print axioms XuGap.MagneticGrid.Centered.spin_sq
#print axioms XuGap.MagneticGrid.Centered.localized.of_norm
#print axioms XuGap.MagneticGrid.Centered.wave_slot
#print axioms XuGap.MagneticGrid.Centered.wave_plus
#print axioms XuGap.MagneticGrid.Centered.wave_sq

/-!
# The full tagged gauge history and the actual microscopic rows on each draw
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

open MeasureTheory Filter
open scoped ENNReal
attribute [local instance] Choices.finite

structure Paths (n m : ℕ) where
  past : Type
  source : Config m → past → Config n
  back : Config m → past → (RootColor m → ℝ) → RootColor n → ℝ
  take : Config m → (past → ℝ≥0∞) → ℝ≥0∞
  mono : ∀ V, Monotone (take V)

def Paths.start (e : m = n) : Paths n m := by
  subst m
  exact ⟨Unit,fun V _ => V,fun _ _ p => p,fun _ f => f (),fun _ _ _ h => h ()⟩

def Paths.join (H : Paths n m) (d : Draw m k) (D : Layer m k) : Paths n k where
  past := Config m × d.P.label × H.past
  source _ z := H.source z.1 z.2.2
  back V z p := H.back z.1 z.2.2 (carry (D.S (d.input z.2.1 (z.1,V))) p)
  take V f := ∫⁻ U, ∑ t : d.P.label,
    ENNReal.ofReal (d.mass t U V) * H.take U (fun z => f (U,t,z)) ∂linkMeasure m
  mono _ _ _ h := lintegral_mono fun U => sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (H.mono U (fun z => h (U,t,z))) bot_le

def Paths.move (H : Paths n m) (e : m = k) : Paths n k := e ▸ H

def Paths.along (H : Paths n m) (E : Loss n) : Loss m :=
  fun p q V => H.take V fun z => E (H.back V z p) (H.back V z q) (H.source V z)

theorem Paths.along_start (e : m = n) (E : Loss n) :
    (Paths.start e).along E = E.move e.symm := by
  subst m
  rfl

theorem Paths.along_join (H : Paths n m) (d : Draw m k) (D : Layer m k) (E : Loss n) :
    (H.join d D).along E = d.spend D (H.along E) := rfl

theorem Paths.along_move (H : Paths n m) (e : m = k) (E : Loss n) :
    (H.move e).along E = (H.along E).move e := by
  subst k
  rfl

variable {t : PrimaryHistory} {σ : HistoryScale}

def Schedule.pathsAt (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) : (l : ℕ) → l ≤ t.depth → Paths n (t.side l)
  | 0,_ => Paths.start first
  | i+1,hl => (z.pathsAt h first i (Nat.le_of_succ_le hl)).join
      (z.draw i hl) (z.layer h i hl)

def Schedule.paths (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = m) : Paths n m :=
  (z.pathsAt h first t.depth le_rfl).move side

variable (z : Schedule t σ) (h : TaylorHistory t σ) (first : t.side 0 = n)
    (side : t.side t.depth = m)

theorem Schedule.path_loss (E : Loss n) :
    (z.paths h first side).along E = z.loss h first side E := by
  rw [paths,Paths.along_move,loss]
  apply congrArg (fun r : Loss (t.side t.depth) => r.move side)
  suffices ∀ l, ∀ hl : l ≤ t.depth, (z.pathsAt h first l hl).along E = z.lossAt h first E l hl
    from this _ _
  intro l hl
  induction l with
  | zero => rw [pathsAt,Paths.along_start,lossAt]
  | succ i ih => rw [pathsAt,Paths.along_join,ih,lossAt]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Paths.along_start
#print axioms XuGap.MagneticGrid.Centered.Paths.along_join
#print axioms XuGap.MagneticGrid.Centered.Paths.along_move
#print axioms XuGap.MagneticGrid.Centered.Schedule.path_loss

/-!
# Marginalization to the original link measure for every nonnegative integrable test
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
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

def Paths.matchesChain (H : Paths n m) (T : Chain n m) : Prop :=
  ∀ f : Config n → ℝ, Measurable f → Integrable f (linkMeasure n) → (∀ U, 0 ≤ f U) →
  ∀ V, H.take V (fun z => ENNReal.ofReal (f (H.source V z))) = ENNReal.ofReal (T.out f V)

theorem Paths.matchesChain.join {H : Paths n m} {T : Chain n m} (a : H.matchesChain T)
    (d : Draw m k) (D : Layer m k) : (H.join d D).matchesChain (T.step d.bond) := by
  intro f hf hi hn V
  have t := (chain_integral T f hf hi).2.1
  have p := chain_positive T f hn
  rw [Chain.out,Bond.out,Draw.bond,ofReal_integral_eq_lintegral_ofReal (d.P.held_int d.hy t V)
    (Eventually.of_forall fun U => mul_nonneg (p U) (d.bond.pos U V))]
  dsimp only [Paths.join]
  refine lintegral_congr fun U => ?_
  simp_rw [a f hf hi hn]
  rw [←sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun i _ => d.mass_pos i U V),
    ENNReal.ofReal_mul (p U),mul_comm]
  rfl

variable {t : PrimaryHistory} {σ : HistoryScale}
variable (z : Schedule t σ) (h : TaylorHistory t σ) (first : t.side 0 = n)
    (side : t.side t.depth = m)

theorem Schedule.path_chain (l : ℕ) (hl : l ≤ t.depth) :
    (z.pathsAt h first l hl).matchesChain (z.bonds.chain first l hl) := by
  induction l with
  | zero =>
    subst n
    rw [pathsAt]
    intro f _ _ _ V
    rw [z.bonds.start]
    rfl
  | succ i ih =>
    rw [pathsAt,HistoryBonds.chain]
    exact (ih _).join _ _

theorem Schedule.path_marginal :
    (z.paths h first side).matchesChain (z.bonds.through first side) := by
  subst m
  exact z.path_chain h first _ le_rfl

def Paths.integrate (H : Paths n m) (f : Config m → H.past → ℝ≥0∞) :=
  ∫⁻ V, H.take V (f V) ∂linkMeasure m

theorem Schedule.original_links (f : Config n → ℝ) (hf : Measurable f)
    (hi : Integrable f (linkMeasure n)) (hn : ∀ U, 0 ≤ f U) :
    (z.paths h first side).integrate
      (fun V a => ENNReal.ofReal (f ((z.paths h first side).source V a))) =
        ENNReal.ofReal (∫ U, f U ∂linkMeasure n) := by
  let T := z.bonds.through first side
  obtain ⟨_,i,b⟩ := chain_integral T f hf hi
  rw [←b,ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall (chain_positive T f hn))]
  exact lintegral_congr (z.path_marginal h first side f hf hi hn)

theorem Schedule.original_unit :
    (z.paths h first side).integrate (fun _ _ => 1) = 1 := by
  simpa [measureReal_def] using z.original_links h first side (fun _ => 1) measurable_const
    (integrable_const 1) (fun _ => zero_le_one)

variable {S : MagneticScales} {b : Micro S}

theorem Schedule.original_scalar (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = b.side) (side : t.side t.depth = S.n) (c : Column b) :
    (z.paths h first side).integrate (fun V a =>
      ENNReal.ofReal (Real.exp (-b.u)*c.density ((z.paths h first side).source V a))) =
        ENNReal.ofReal c.compensated := by
  have a := z.original_links h first side (fun U => Real.exp (-b.u)*c.density U)
    (measurable_const.mul (density_meas c)) ((density_integrable c).const_mul _)
    (fun U => mul_nonneg (Real.exp_pos _).le (density_nonneg _ _))
  rw [integral_const_mul] at a
  exact a

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Paths.matchesChain.join
#print axioms XuGap.MagneticGrid.Centered.Schedule.path_chain
#print axioms XuGap.MagneticGrid.Centered.Schedule.path_marginal
#print axioms XuGap.MagneticGrid.Centered.Schedule.original_links
#print axioms XuGap.MagneticGrid.Centered.Schedule.original_unit
#print axioms XuGap.MagneticGrid.Centered.Schedule.original_scalar

/-!
# One changed line against the original retained rows on the full history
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
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}

def Paths.rows (H : Paths n k) (V : Config k) (a : H.past) (i : RootColor k) :=
  waveField (H.back V a (pointRow i)) 0

def rowSum [NeZero n] (U : Config n) (B T : RootColor k → Fields n) :=
  ∑ i, ∑ j, response (plusKet n) (fineKet U) (B i-T i) (B j)

theorem row_term [NeZero n] (U : Config n) (B T : RootColor k → Fields n)
    (i j : RootColor k) :
    response (plusKet n) (fineKet U) (B i-T i) (B j) ≤ rowSum U B T := by
  have a (s t) : 0 ≤ response (plusKet n) (fineKet U) (B s-T s) (B t) := by
    obtain ⟨_,l,e⟩ := plus_choice n
    obtain ⟨_,r,w⟩ := fine_choice U
    rw [e,w]
    exact response_nn l r _ _
  exact (single_le_sum (s:=univ) (fun t _ => a i t) (mem_univ j)).trans
    (single_le_sum (s:=univ) (fun s _ => sum_nonneg fun t _ => a s t) (mem_univ i))

theorem changes_rowSum [NeZero n] (U : Config n) (B T : RootColor k → Fields n)
    (i j : RootColor k) :
    changes (plusKet n) (fineKet U) (B i) (B j) (T i) (T j) ≤ 4*rowSum U B T := by
  unfold changes mixed
  linarith only [row_term U B T i i,row_term U B T i j,row_term U B T j i,row_term U B T j j]

def fitsRows (b : Micro S) (i : FlatSite m) (C : ℝ) (T : RootColor S.n → Fields b.side) :=
  ∀ k, inside m ≤ sampleProfile i S.n k.1 →
    localized (sampleProfile i b.side) (C*b.mass) (T k)

def observedLoss (b : Micro S) (H : Paths b.side S.n)
    (T : Config S.n → H.past → RootColor S.n → Fields b.side) (V : Config S.n) (a : H.past) :=
  ENNReal.ofReal (40 * (Real.exp (-b.u) * twistedGauge b.β (H.source V a)) *
    rowSum (H.source V a) (H.rows V a) (T V a))

theorem point_cost (H : Paths b.side S.n)
    (T : Config S.n → H.past → RootColor S.n → Fields b.side) (V : Config S.n) (a : H.past)
    (r : fitsRows b i C (T V a)) (s : fitsRows b j D (T V a)) (k l : RootColor S.n)
    (u : inside m ≤ sampleProfile i S.n k.1) (w : inside m ≤ sampleProfile j S.n l.1) :
    switchLoss b i j C D (H.back V a (pointRow k)) (H.back V a (pointRow l)) (H.source V a)
      ≤ observedLoss b H T V a := by
  refine (loss_le (r k u) (s l w) _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold rowCharge
  have q := mul_nonneg (Real.exp_pos (-b.u)).le (gauge_positive b.β (H.source V a))
  refine (mul_le_mul_of_nonneg_left
    (changes_rowSum (H.source V a) (H.rows V a) (T V a) k l) (mul_nonneg (by norm_num) q)).trans_eq ?_
  ring

theorem averaged_le (H : Paths b.side S.n)
    (T : Config S.n → H.past → RootColor S.n → Fields b.side)
    (r : ∀ V a, fitsRows b i C (T V a)) (s : ∀ V a, fitsRows b j D (T V a)) :
    (∫⁻ V, interiorLoss i j (H.along (switchLoss b i j C D)) V ∂linkMeasure S.n)
      ≤ H.integrate (observedLoss b H T) := by
  refine lintegral_mono fun V => iSup_le fun k => iSup_le fun u =>
    iSup_le fun l => iSup_le fun w => H.mono V ?_
  intro a
  exact point_cost H T V a (r V a) (s V a) k l u w

theorem fits_of_support {T : RootColor S.n → Fields b.side} {t : ℝ} (ht : 0 < t)
    (plus : ∀ k, T k ∈ physicalPlus b.side)
    (support : ∀ k, inside m ≤ sampleProfile i S.n k.1 →
      ∀ x, sampleProfile i b.side x < t → T k x = 0)
    (cost : ∀ k, ‖T k‖^2 ≤ C*b.mass*t) : fitsRows b i C T :=
  fun k r => localized.of_norm ht (plus k) (support k r) (cost k)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.row_term
#print axioms XuGap.MagneticGrid.Centered.changes_rowSum
#print axioms XuGap.MagneticGrid.Centered.point_cost
#print axioms XuGap.MagneticGrid.Centered.averaged_le
#print axioms XuGap.MagneticGrid.Centered.fits_of_support

/-!
# A fixed change of rows before sending the cutoff to infinity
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
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}

def remains (b : Micro S) (i : FlatSite m) (t : ℝ) (T : RootColor S.n → Fields b.side) :=
  ∀ k, inside m ≤ sampleProfile i S.n k.1 →
    ∀ x, sampleProfile i b.side x < t → T k x = 0

def replacement (b : Micro S) (i j : FlatSite m) (H : Paths b.side S.n)
    (K t ε : ℝ) : Prop :=
  ∃ T : Config S.n → H.past → RootColor S.n → Fields b.side,
    (∀ V a, (∀ k, T V a k ∈ physicalPlus b.side) ∧
      remains b i t (T V a) ∧ remains b j t (T V a) ∧ ∀ k, ‖T V a k‖^2 ≤ K*b.mass) ∧
    H.integrate (observedLoss b H T) ≤ ENNReal.ofReal (b.vac.compensated*ε)

theorem replacement.le {H : Paths b.side S.n} {K t ε : ℝ}
    (g : replacement b i j H K t ε) (p : 0 < t) :
    (∫⁻ V, interiorLoss i j (H.along (switchLoss b i j (K/t) (K/t))) V ∂linkMeasure S.n)
      ≤ ENNReal.ofReal (b.vac.compensated*ε) := by
  obtain ⟨T,w,r⟩ := g
  have k (V a l) : ‖T V a l‖^2 ≤ K/t * b.mass * t := by
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ p.ne']
    exact (w V a).2.2.2 l
  exact (averaged_le H T (fun V a => fits_of_support p (w V a).1 (w V a).2.1 (k V a))
    (fun V a => fits_of_support p (w V a).1 (w V a).2.2.1 (k V a))).trans r

def switched (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (i j : FlatSite m) (b : Micro S) (K t ε y : ℝ) : Prop :=
  ∃ (s : PrimaryHistory) (h : TaylorHistory s σ) (z : Schedule s σ)
    (side : s.side s.depth = S.n) (L : σ.L = b.L) (N : s.depth = b.N),
    z.endsBelow y ∧
    let first := h.finest b side L N
    (∀ᵐ V ∂(linkMeasure S.n).restrict (patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)),
      ∀ q : V ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4),
        unmarkedAt h side v₀ q ((z.result h first side (vacuum b)).v V)) ∧
    replacement b i j (z.paths h first side) K t ε

theorem switched.average {K t ε : ℝ} (p : 0 < t) (good : 0 < b.vac.integral)
    (k : ε < patchFraction (σ:=σ) v₀ y) (s : switched (σ:=σ) v₀ i j b K t ε y) :
    averaged (σ:=σ) v₀ i j b (K/t) (K/t) y := by
  obtain ⟨t₀,h,z,side,L,N,c,ae,g⟩ := s
  refine ⟨t₀,h,z,side,L,N,c,ae,?_⟩
  let first := h.finest b side L N
  rw [←z.path_loss h first side]
  refine (g.le p).trans_lt ?_
  have m : 0 < b.vac.compensated := mul_pos (Real.exp_pos _) good
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos m (patch_fraction_pos (σ:=σ) v₀ y))).mpr
    (mul_lt_mul_of_pos_left k m)

def canSwitch (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (i j : FlatSite m) (Y : Boxes S) (u φ : ℕ → ℕ) (y : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ K t : ℝ, 0 < K ∧ 0 < t ∧
    ∃ᶠ w in inOrder, switched (σ:=σ) v₀ i j (Y.meshStage u φ w) K t ε y

theorem canSwitch.select {Y : Boxes S} {u φ : ℕ → ℕ}
    (s : canSwitch (σ:=σ) v₀ i j Y u φ y) (fine : StrictMono φ) :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ w in inOrder, averaged (σ:=σ) v₀ i j (Y.meshStage u φ w) C C y := by
  have r := patch_fraction_pos (σ:=σ) v₀ y
  obtain ⟨K,t,a,b,g⟩ := s _ (half_pos r)
  obtain ⟨k,hk,L,hL⟩ := fixed_time p Y
  refine ⟨K/t,div_pos a b,?_⟩
  refine (g.and_eventually ((mesh_cutoff fine).eventually (eventually_ge_atTop L))).mono ?_
  intro w h
  exact h.1.average b (raw_sector_margins hk (hL _ _ h.2)).1 (half_lt_self r)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.replacement.le
#print axioms XuGap.MagneticGrid.Centered.switched.average
#print axioms XuGap.MagneticGrid.Centered.canSwitch.select
