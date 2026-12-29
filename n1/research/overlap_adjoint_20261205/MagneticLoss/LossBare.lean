import LossSquare
import LossDraw

/-!
# The two plus spins give exactly two copies of the original paired line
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

open scoped Classical
def siteMask (F : Set (Site n)) (i : RootColor n) : ℝ := if i.1 ∈ F then 1 else 0

theorem siteMask.nn (F : Set (Site n)) (i : RootColor n) : 0 ≤ siteMask F i := by
  unfold siteMask; split <;> norm_num

theorem response_one (a : State n) (i : RootColor n) (y : Fields n) :
    response (plusKet n) a (fieldUnit i 1) y = response (plusKet n) a (fieldUnit i 0) y := by
  simpa only [zero_smul,zero_add,one_smul,norm_zero,norm_one,zero_pow (by decide : (2:ℕ) ≠ 0),
    one_pow,one_mul,unit_pair] using response_line (plusKet n) a (fieldUnit i 0) y 0 1

theorem sum_region (a : State n) (F : Set (Site n)) (y : Fields n) :
    ∑ k, response (plusKet n) a (regionSlots F k) y =
    2 * ∑ i : RootColor n, siteMask F i * response (plusKet n) a (fieldUnit i 0) y := by
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type,sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases t : x ∈ F
  · simp [Fin.sum_univ_four,regionSlots,basisMode,siteMask,t,response_one,response_at_zero,two_mul]
  simp [regionSlots,siteMask,t,response_at_zero]

theorem area_count (F G : Set (Site n)) (a : State n) :
    areaProbe F G a = 4 * ∑ i : RootColor n, ∑ j : RootColor n, siteMask F i * siteMask G j *
      response (plusKet n) a (fieldUnit i 0) (fieldUnit j 0) := by
  rw [areaProbe,sumProbe.eval,sum_comm]
  simp_rw [sum_region,←Finset.mul_sum]
  rw [sum_comm]
  conv_lhs =>
    enter [2,2,i]
    rw [←Finset.mul_sum]
    enter [2,2,j]
    rw [response_swap]
  simp_rw [sum_region]
  simp only [Finset.mul_sum,mul_assoc]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [response_swap]
  ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.siteMask.nn
#print axioms XuGap.MagneticGrid.Centered.response_one
#print axioms XuGap.MagneticGrid.Centered.sum_region
#print axioms XuGap.MagneticGrid.Centered.area_count

/-!
# The same nonnegative regional trace between its bare and terminal readings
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

variable {F G : Set (Site n)} {a : State n} {φ ψ : Site n → ℝ} {t : ℝ}

theorem area_lower (p : pairCone a) {i j : RootColor n} (hi : i.1 ∈ F) (hj : j.1 ∈ G) :
    4 * signal (pointRow i) (pointRow j) a ≤ areaProbe F G a := by
  let q (i j : RootColor n) := siteMask F i * siteMask G j *
    response (plusKet n) a (fieldUnit i 0) (fieldUnit j 0)
  have u (i j) : 0 ≤ q i j :=
    mul_nonneg (mul_nonneg (siteMask.nn _ i) (siteMask.nn _ j))
      (p _ _ (field_plus i) (field_plus j))
  rw [area_count]
  refine mul_le_mul_of_nonneg_left (le_trans (b:=q i j) ?_ ?_) (by norm_num)
  · simp [q,signal,point_field,siteMask,hi,hj]
  exact (single_le_sum (f:=q i) (fun j _ => u i j) (mem_univ j)).trans
    (single_le_sum (f:=fun k => ∑ l, q k l)
      (fun k _ => sum_nonneg fun l _ => u k l) (mem_univ i))

theorem mask_le (p : ∀ i, 0 ≤ φ i) (u : ∀ i ∈ F, t ≤ φ i) (i : RootColor n) :
    t * siteMask F i ≤ φ i.1 := by
  unfold siteMask
  split_ifs with h
  · simpa using u i.1 h
  simpa using p i.1

theorem area_upper (p : pairCone a) (h : 0 ≤ t)
    (b : ∀ i, 0 ≤ φ i) (c : ∀ i, 0 ≤ ψ i)
    (u : ∀ i ∈ F, t ≤ φ i) (v : ∀ i ∈ G, t ≤ ψ i) (r : ℝ) :
    (t*r)^2 * areaProbe F G a ≤ 4 * (r^2 * ∑ i : RootColor n, ∑ j : RootColor n,
      φ i.1 * ψ j.1 * response (plusKet n) a (fieldUnit i 0) (fieldUnit j 0)) := by
  rw [area_count,mul_pow,mul_left_comm _ (4:ℝ),mul_comm (t^2) (r^2),mul_assoc (r^2)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r))
    (by norm_num : (0:ℝ) ≤ 4)
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [←mul_assoc,show t^2*(siteMask F i*siteMask G j)=(t*siteMask F i)*(t*siteMask G j) by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mask_le b u i) (mask_le c v j) (mul_nonneg h (siteMask.nn _ _)) (b _))
    (p _ _ (field_plus i) (field_plus j))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.area_lower
#print axioms XuGap.MagneticGrid.Centered.mask_le
#print axioms XuGap.MagneticGrid.Centered.area_upper

/-!
# Recovering the original bare coefficients at the unchanged mass and gauge normalization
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
variable {d : ℕ}
variable {A E : ℝ}

def descendants (S : MagneticScales) (i : FlatSite m) (d : ℝ) (n : ℕ) [NeZero n] : Set (Site n) :=
  {x | ∃ y : Site S.n, inside m ≤ sampleProfile i S.n y ∧ reaches d y x}

def reachLeft (t : PrimaryHistory) (A : ℝ) (l : ℕ) := leftRadius t A t.depth - leftRadius t A l

theorem reachLeft.endpt (t : PrimaryHistory) (A : ℝ) : reachLeft t A t.depth = 0 :=
  sub_self _

theorem reachLeft.bound (t : PrimaryHistory) (A : ℝ) (p : 0 ≤ A) (l : ℕ)
    (side : t.side t.depth = S.n) : reachLeft t A l ≤ (2+3*A)/(S.n:ℝ) := by
  rw [reachLeft,leftRadius_end,side]
  exact sub_le_self _ (leftRadius_nn p t l)

theorem descendants.cover (S : MagneticScales) (i : FlatSite m) (h : TaylorHistory t σ)
    (p : 0 ≤ A) (l : ℕ) (hl : l < t.depth) {w : ℝ} (f : w ≤ nativeRadius t l + reachExtra t A l) :
    coversRegion (descendants S i (reachLeft t A l) (t.side l))
      (descendants S i (reachLeft t A (l+1)) (t.side (l+1))) w := by
  rintro x ⟨y,q,r⟩ z g
  refine ⟨y,q,(r.trans g).mono ?_⟩
  unfold reachLeft
  linarith only [f,short_step h p hl]

theorem descendants.native (S : MagneticScales) (i : FlatSite m) (h : TaylorHistory t σ)
    (p : 0 ≤ A) (l : ℕ) (hl : l < t.depth) :
    coversRegion (descendants S i (reachLeft t A l) (t.side l))
      (descendants S i (reachLeft t A (l+1)) (t.side (l+1))) (nativeRadius t l) := by
  exact descendants.cover S i h p l hl (le_add_of_nonneg_right (by unfold reachExtra; positivity))

theorem descendants.meet (S : MagneticScales) (i : FlatSite m) {x : Site S.n}
    (z : inside m ≤ sampleProfile i S.n x) : x ∈ descendants S i 0 S.n :=
  ⟨x,z,reaches.self x⟩

theorem descendants.price (i : FlatSite m) (s : interiorSafe m E) (n : ℕ)
    [NeZero n] : ∀ x ∈ descendants S i E n, inside m/2 ≤ sampleProfile i n x := by
  rintro x ⟨y,q,r⟩
  exact s i S.n n y x q r

theorem area_bare (S : MagneticScales) (b : Micro S) (a : 2 < m) (i j : FlatSite m)
    (s : interiorSafe m E) (U : Config b.side) :
    (inside m/2*b.mass)^2 *
    densityAt (vacuum b) (descendants S i E b.side) (descendants S j E b.side) U ≤
      4 * (Real.exp (-b.u) * (b.meshColumn a i j).density U) := by
  have q := area_upper (φ:=sampleProfile i b.side) (ψ:=sampleProfile j b.side)
    (vacuum_cone b U) (half_pos (inside_pos m)).le
    (fun k => (mesh_unit a i (unitSite k)).1) (fun k => (mesh_unit a j (unitSite k)).1)
    (descendants.price (S:=S) i s b.side) (descendants.price (S:=S) j s b.side) b.mass
  refine q.trans (le_of_eq ?_)
  have v (x y : RootColor b.side) :
      response (plusKet b.side) ((vacuum b).v U) (fieldUnit x 0) (fieldUnit y 0) =
      Real.exp (-b.u) * twistedGauge b.β U *
        response (plusKet b.side) (fineKet U) (fieldUnit x 0) (fieldUnit y 0) := by
    simpa only [signal,point_field] using vacuum_signal b (pointRow x) (pointRow y) U
  simp_rw [v]
  obtain ⟨_,l,hl⟩ := plus_choice b.side
  obtain ⟨_,w,hw⟩ := fine_choice U
  unfold Column.density Micro.meshColumn pieceRead sampleProfile
  simp only [hl,hw,response_sum_sites l w,Finset.mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
  ring

theorem area_start (b : Micro S) (a : 2 < m) (i j : FlatSite m)
    (s : interiorSafe m E) :
    (inside m/2*b.mass)^2 *
    areaMass (vacuum b) (descendants S i E b.side) (descendants S j E b.side) ≤
      4 * (b.meshColumn a i j).compensated := by
  rw [areaMass,Column.compensated,Column.integral,←integral_const_mul,←integral_const_mul,
    ←integral_const_mul]
  exact integral_mono ((densityAt.int _ _ _).const_mul _)
    (((density_integrable _).const_mul _).const_mul _) (area_bare S b a i j s)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.reachLeft.endpt
#print axioms XuGap.MagneticGrid.Centered.reachLeft.bound
#print axioms XuGap.MagneticGrid.Centered.descendants.cover
#print axioms XuGap.MagneticGrid.Centered.descendants.native
#print axioms XuGap.MagneticGrid.Centered.descendants.meet
#print axioms XuGap.MagneticGrid.Centered.descendants.price
#print axioms XuGap.MagneticGrid.Centered.area_bare
#print axioms XuGap.MagneticGrid.Centered.area_start
