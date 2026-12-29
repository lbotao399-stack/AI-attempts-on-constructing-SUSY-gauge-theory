import LocalJoint
import LocalRate

/-!
# Insertion error paid on the very same schedule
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

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

variable {t : PrimaryHistory} {σ : HistoryScale} {z : Schedule t σ}
    {u : ℕ} {A B C r ε : ℝ} {s : ℕ → ℝ} {R : factors z}
    [NeZero m] {i j : FlatSite m}

def admitsFlow {H : Paths b.side S.n} (P Q : record H) (u : ℕ) (r C : ℝ) : Prop :=
  ∃ _ : MeasurableSpace H.past, ∃ a : historyLaw H, seen P ∧ seen Q ∧
    Nonempty (jointFlow u b.N r C b.vac.compensated (fourReadings a P Q))

theorem Schedule.from_measured (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = b.side) (side : t.side t.depth = S.n)
    (R : factors z) (q : measuredFactors R)
    (f : ∀ [MeasurableSpace (z.paths h first side).past] (a : historyLaw (z.paths h first side)),
      IsProbabilityMeasure a.law →
      Measure.map (Function.uncurry (z.paths h first side).source) a.law = linkMeasure b.side →
      seen (z.product h first side (z.initial h)) → seen (z.product h first side R) →
      Nonempty (jointFlow u b.N r C b.vac.compensated
        (fourReadings a (z.product h first side (z.initial h)) (z.product h first side R)))) :
    admitsFlow (z.product h first side (z.initial h)) (z.product h first side R) u r C := by
  obtain ⟨inst,⟨a⟩,p,v⟩ := z.coupled_rows h first side R q
  obtain ⟨w,y⟩ := z.original_measure h first side a
  exact ⟨inst,a,p,v,f a w y p v⟩

theorem Schedule.original_correct (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = k) :
    correct (z.product h first side (z.initial h)) :=
  (z.initial_prod h first _ le_rfl).move side

theorem localFactors.flow (g : localFactors R A s) (p : 0 ≤ A) (N : t.depth = b.N)
    (L : σ.L = b.L) (price : calibrated b s B) (h : TaylorHistory t σ)
    (first : t.side 0 = b.side) (side : t.side t.depth = S.n)
    (safe : interiorSafe m ((2+3*A)/S.n))
    (q : admitsFlow (z.product h first side (z.initial h)) (z.product h first side R) u r C)
    (hr : 0 < r) (lr : r < 1) (hc : 0 ≤ C) (small : finalCost r C * (r^30)^u ≤ ε) :
    replacement b i j (z.paths h first side) (coefficient S B) (inside m/2) ε := by
  obtain ⟨inst,a,w,v,⟨f⟩⟩ := q
  haveI := (z.original_measure h first side a).1
  have odd : Odd σ.L := by rw [L,Micro.L]; exact (by decide : Odd 3).pow
  have x := (z.original_cost h first side odd).bounded
  have y := (g.bound p N price h first side).bounded
  have b₀ : 0 ≤ b.vac.compensated := mul_nonneg (Real.exp_pos _).le (vac_nonneg b)
  exact g.replace p N price h first side safe (a.control w v x y
    (z.original_correct h first side) f hr lr hc b₀ small)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.from_measured
#print axioms XuGap.MagneticGrid.Centered.Schedule.original_correct
#print axioms XuGap.MagneticGrid.Centered.localFactors.flow

/-!
# Selection of a single change level before the ordered physical limits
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

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

variable {σ : HistoryScale} {p : PatchChoice} {r J D e y C A B ε : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J D e}
variable [NeZero m] {i j : FlatSite m} {l : ℕ}

def localStage (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J D e)
    (b : Micro S) (l : ℕ) (A B C y : ℝ) : Prop :=
  ∃ (t : PrimaryHistory) (h : TaylorHistory t σ) (z : Schedule t σ)
    (side : t.side t.depth = S.n) (L : σ.L = b.L) (N : t.depth = b.N),
    z.endsBelow y ∧
    let first := h.finest b side L N
    (∀ᵐ V ∂(linkMeasure S.n).restrict (patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)),
      ∀ q : V ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4),
        unmarkedAt h side v₀ q ((z.result h first side (vacuum b)).v V)) ∧
    ∃ R : factors z, ∃ s, placements R A s ∧ calibrated b s B ∧
      admitsFlow (z.product h first side (z.initial h)) (z.product h first side R)
        l (decayRate σ) C

theorem localStage.switch (w : localStage (σ:=σ) v₀ b l A B C y)
    (a : 0 ≤ A) (safe : interiorSafe m ((2+3*A)/S.n)) (c : 0 ≤ C)
    (small : finalCost (decayRate σ) C * (decayRate σ ^ 30)^l ≤ ε) :
    switched (σ:=σ) v₀ i j b (coefficient S B) (inside m/2) ε y := by
  obtain ⟨t,h,z,side,L,N,cap,g,R,s,k,p,f⟩ := w
  exact ⟨t,h,z,side,L,N,cap,g,k.local_steps.flow a N L p h (h.finest b side L N)
    side safe f (rate_pos σ) (rate_lt σ) c small⟩

def localStages (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J D e)
    (Y : Boxes S) (u φ : ℕ → ℕ) (m : ℕ) [NeZero m] (y : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ l : ℕ in atTop, ∃ A B : ℝ, 0 ≤ A ∧
    interiorSafe m ((2+3*A)/S.n) ∧
      ∃ᶠ w in inOrder, localStage (σ:=σ) v₀ (Y.meshStage u φ w) l A B C y

theorem localStages.select {Y : Boxes S} {u φ : ℕ → ℕ}
    (a : localStages (σ:=σ) v₀ Y u φ m y) : canSwitch (σ:=σ) v₀ i j Y u φ y := by
  obtain ⟨C,c,f⟩ := a
  intro ε he
  have p := rate_pos σ
  have q := rate_lt σ
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ decayRate σ ^ 30)
    (pow_lt_one₀ p.le q (by decide))).const_mul (finalCost (decayRate σ) C)
  rw [mul_zero] at limit
  obtain ⟨l,⟨A,B,ha,safe,w⟩,k⟩ := (f.and_eventually (limit.eventually (gt_mem_nhds he))).exists
  exact ⟨coefficient S B,inside m/2,coefficient_pos S B,half_pos (inside_pos m),
    w.mono fun _ s => s.switch ha safe c (le_of_lt k)⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.localStage.switch
#print axioms XuGap.MagneticGrid.Centered.localStages.select
