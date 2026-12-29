import LocalProduct

/-!
# Exact telescoping over the original grid sizes and linear growth of a rotation radius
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

open Matrix
variable {t : PrimaryHistory} {σ : HistoryScale}

def nativeRadius (t : PrimaryHistory) (i : ℕ) :=
  2*((t.side (i+1):ℝ)⁻¹-(t.side i:ℝ)⁻¹)

theorem native_total (first : t.side 0 = n) (side : t.side t.depth = m) :
    ∑ i ∈ range t.depth, nativeRadius t i = 2*((m:ℝ)⁻¹-(n:ℝ)⁻¹) := by
  unfold nativeRadius
  rw [←mul_sum,sum_range_sub (fun k => (t.side k:ℝ)⁻¹),first,side]

theorem Schedule.original_cost (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = m) (odd : Odd σ.L) :
    paidRows (z.product h first side (z.initial h)) (2*((m:ℝ)⁻¹-(n:ℝ)⁻¹))
      (∏ i ∈ range t.depth, Real.exp (z.wave i) / σ.L) := by
  rw [←native_total first side]
  exact z.product_cost h first side _ _ _ fun i hi _ _ _ => z.local_layer h odd _ hi _

def reachExtra (t : PrimaryHistory) (A : ℝ) (i : ℕ) :=
  A * (↑(t.depth-i):ℝ) / t.side (i+1)

def reserve (t : PrimaryHistory) (A : ℝ) (i : ℕ) :=
  3*A*((↑(t.depth-i):ℝ)+1)/t.side i

theorem extra_step (h : TaylorHistory t σ) {A : ℝ} (a : 0 ≤ A) {i : ℕ} (v : i < t.depth) :
    reachExtra t A i ≤ reserve t A (i+1) - reserve t A i := by
  have q : (↑(t.depth-(i+1)):ℝ)+1 = (↑(t.depth-i):ℝ) := by exact_mod_cast (by omega :
    t.depth-(i+1)+1 = t.depth-i)
  have e : (t.side i:ℝ) = (σ.L:ℝ) * t.side (i+1) := by exact_mod_cast (h.estimates i v).side
  have p : 1 ≤ (↑(t.depth-i):ℝ) := by exact_mod_cast (by omega : 1 ≤ t.depth-i)
  have r : 3 ≤ (σ.L:ℝ) := by exact_mod_cast σ.hL.le
  have l : (0:ℝ) < σ.L := by linarith
  have m : (0:ℝ) < t.side (i+1) := by exact_mod_cast t.pos _
  rw [reachExtra,reserve,reserve,q,e]
  rw [div_mul_eq_div_div,←sub_div,div_le_div_iff_of_pos_right m,le_sub_comm,div_le_iff₀ l]
  have f : 0 ≤ 2*(↑(t.depth-i):ℝ)*σ.L-3*((↑(t.depth-i):ℝ)+1) := by
    nlinarith only [p,r]
  nlinarith only [mul_nonneg a f]

theorem radius_sum (h : TaylorHistory t σ) (first : t.side 0 = n)
    (side : t.side t.depth = m) {A : ℝ} (a : 0 ≤ A) :
    ∑ i ∈ range t.depth, (nativeRadius t i + reachExtra t A i) ≤ (2+3*A)/m := by
  have q := sum_le_sum (s:=range t.depth) fun i hi => extra_step h a (mem_range.mp hi)
  rw [sum_range_sub (reserve t A)] at q
  have p : 0 ≤ reserve t A 0 := by unfold reserve; positivity
  have u : reserve t A t.depth = 3*A/m := by simp [reserve,side]
  rw [sum_add_distrib,native_total first side,add_div,div_eq_mul_inv (2:ℝ)]
  linarith only [q,u,p,show 0 ≤ (n:ℝ)⁻¹ by positivity]

theorem Schedule.paid_radius (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = m)
    (R : factors z) {A : ℝ} (p : 0 ≤ A) (r : ℕ → ℝ)
    (b : ∀ i hi U a V, rowEstimate (R i hi U a V) (nativeRadius t i + reachExtra t A i) (r i)) :
    paidRows (z.product h first side R) ((2+3*A)/m) (∏ i ∈ range t.depth, r i) :=
  (z.product_cost h first side _ _ _ b).adjust (radius_sum h first side p) le_rfl

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.native_total
#print axioms XuGap.MagneticGrid.Centered.Schedule.original_cost
#print axioms XuGap.MagneticGrid.Centered.extra_step
#print axioms XuGap.MagneticGrid.Centered.radius_sum
#print axioms XuGap.MagneticGrid.Centered.Schedule.paid_radius

/-!
# The signed step calibration against the original bare insertion weight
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

variable {S : MagneticScales} {b : Micro S}

def coefficient (S : MagneticScales) (B : ℝ) := Real.exp B / (S.a^4*S.h⁻¹^2)

theorem coefficient_pos (S : MagneticScales) (B : ℝ) : 0 < coefficient S B := by
  have e := S.ha
  have a := S.hh
  unfold coefficient
  positivity

theorem coefficient_mass (b : Micro S) (B : ℝ) :
    coefficient S B * b.mass = Real.exp B / ((b.L:ℝ)^b.N * ∏ j, b.eigenvalue j) := by
  have e := S.ha
  have a := S.hh
  rw [coefficient,(micro_mass b).1,←mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

def calibrated (b : Micro S) (r : ℕ → ℝ) (B : ℝ) :=
  ∃ w q : ℕ → ℝ, (∀ i : Fin b.N,
    r i*((b.L:ℝ)*b.eigenvalue i) ≤ Real.exp (w (i.val+1)-w i + q i)) ∧
    w b.N - w 0 + ∑ i ∈ range b.N, q i ≤ B

theorem calibrated.mass {r : ℕ → ℝ} {B : ℝ} (h : calibrated b r B)
    (p : ∀ i, i < b.N → 0 ≤ r i) :
    ∏ i ∈ range b.N, r i ≤ coefficient S B * b.mass := by
  obtain ⟨w,q,a,f⟩ := h
  have l : 0 < (b.L:ℝ) := by unfold Micro.L; positivity
  have e : 0 < ∏ i, b.eigenvalue i := prod_pos fun i _ => b.wave i
  have g := prod_le_prod (s:=univ) (fun (i : Fin b.N) _ =>
    mul_nonneg (p i i.isLt) (mul_nonneg l.le (b.wave i).le)) (fun i _ => a i)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Fin.prod_univ_eq_prod_range r,←Real.exp_sum,Fin.sum_univ_eq_sum_range
      (fun i => w (i+1)-w i + q i),sum_add_distrib,sum_range_sub] at g
  rw [coefficient_mass,le_div_iff₀ (by positivity)]
  exact g.trans (Real.exp_le_exp.mpr f)

theorem calibrated.of_ratio (b : Micro S) (q w z r : ℕ → ℝ) (B : ℝ)
    (a : ∀ i : Fin b.N,
      r i * Real.exp (z i) * b.eigenvalue i ≤ Real.exp (w (i.val+1)-w i + q i))
    (f : w b.N - w 0 + ∑ i ∈ range b.N, q i ≤ B) :
    calibrated b (fun i => r i * Real.exp (z i) / b.L) B := by
  refine ⟨w,q,fun i => ?_,f⟩
  have l : (b.L:ℝ) ≠ 0 := by unfold Micro.L; positivity
  rw [←mul_assoc,div_mul_cancel₀ _ l]
  exact a i

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.coefficient_pos
#print axioms XuGap.MagneticGrid.Centered.coefficient_mass
#print axioms XuGap.MagneticGrid.Centered.calibrated.mass
#print axioms XuGap.MagneticGrid.Centered.calibrated.of_ratio

/-!
# From the signed calibration to all the localized comparison rows on a common history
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

open Matrix MeasureTheory
open scoped ENNReal
variable {t : PrimaryHistory} {σ : HistoryScale} {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {A B ε : ℝ} {s : ℕ → ℝ} {z : Schedule t σ} {R : factors z}

def localFactors (R : factors z) (A : ℝ) (s : ℕ → ℝ) :=
  ∀ i hi U a V, rowEstimate (R i hi U a V) (nativeRadius t i + reachExtra t A i) (s i)

theorem localFactors.pos (q : localFactors R A s) (i : ℕ) (hi : i < t.depth) :
    0 ≤ s i := by
  haveI := (z.draw i hi).P.finite
  obtain ⟨a⟩ : Nonempty (z.draw i hi).P.label := by
    by_contra h
    haveI := not_nonempty_iff.mp h
    have g := (z.draw i hi).P.unit 1
    simp at g
  exact (q i hi 1 a 1).pos

theorem localFactors.bound (g : localFactors R A s) (p : 0 ≤ A) (N : t.depth = b.N)
    (price : calibrated b s B) (h : TaylorHistory t σ) (first : t.side 0 = b.side)
    (side : t.side t.depth = S.n) :
    paidRows (z.product h first side R) ((2+3*A)/S.n) (coefficient S B*b.mass) := by
  refine (z.paid_radius h first side R p s g).adjust le_rfl ?_
  rw [N]
  exact price.mass (fun i hi => g.pos i (by rwa [N]))

def matrixRows {H : Paths n k} (P : record H) (V : Config k) (a : H.past) (i : RootColor k) :=
  actColumn (P V a)ᴴ (fieldUnit i 0)

variable [NeZero m] {i j : FlatSite m}

theorem rowEstimate.accepted {M : Matrix (Slot S.n) (Slot b.side) ℂ} {d K : ℝ}
    (g : rowEstimate M d (K*b.mass)) (p : interiorSafe m d) (i j : FlatSite m) :
    let T := fun l => actColumn Mᴴ (fieldUnit l 0)
    (∀ l, T l ∈ physicalPlus b.side) ∧ remains b i (inside m/2) T ∧
      remains b j (inside m/2) T ∧ ∀ l, ‖T l‖^2 ≤ K*b.mass := by
  refine ⟨fun l => g.reach.plus (field_plus l),g.reach.applied.remains p i,
    g.reach.applied.remains p j,fun l => ?_⟩
  simpa only [unit_norm,one_pow,mul_one] using g.bound (fieldUnit l 0)

theorem localFactors.replace (g : localFactors R A s) (p : 0 ≤ A) (N : t.depth = b.N)
    (price : calibrated b s B) (h : TaylorHistory t σ) (first : t.side 0 = b.side)
    (side : t.side t.depth = S.n) (safe : interiorSafe m ((2+3*A)/S.n))
    (err : (z.paths h first side).integrate
      (observedLoss b (z.paths h first side) (matrixRows (z.product h first side R))) ≤
      ENNReal.ofReal (b.vac.compensated*ε)) :
    replacement b i j (z.paths h first side) (coefficient S B) (inside m/2) ε :=
  ⟨matrixRows (z.product h first side R),
    fun V a => (g.bound p N price h first side V a).accepted safe i j,err⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.localFactors.pos
#print axioms XuGap.MagneticGrid.Centered.localFactors.bound
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.accepted
#print axioms XuGap.MagneticGrid.Centered.localFactors.replace
