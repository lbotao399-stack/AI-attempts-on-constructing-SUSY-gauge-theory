import Recovered.Strip

/-! A uniform upper bound for a whole marked column. This may include signed or coincident-label terms. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}
variable {Z : Motion d S.n a} {w : Config S.n → ℝ} {C : ℝ}
variable {M : ℝ}
def bill (t : Scale p S d a r J D e W) (z : Table d S.n a) (k : ℕ)
    (q : U ∈ region p S) (P : WordSum S.n) (M : ℝ) : Prop :=
  wordCost (wordRadius (pairBand t z q k) p.D p.s) P ≤ M*((S.n:ℝ)^4)^2

def maximumCost (t : Scale p S d a r J D e W) (M : ℝ) :=
  S.weight * (Real.exp (3*t.pair.terminal.B^2/4) *
    (1+zeroCost p.D t.pair.terminal.B projectionPrice^4*M))

theorem maximum_pos (t : Scale p S d a r J D e W) (j : 0 ≤ M) :
    0 < maximumCost t M :=
  mul_pos S.weight_pos (mul_pos (Real.exp_pos _) (by positivity))

def charge (t : Scale p S d a r J D e W) (z : Table d S.n a) (k : ℕ)
    (q : U ∈ region p S) (P : WordSum S.n) :=
  let i := selected t z q k
  S.weight * (wordRead (pairFrame t z q k).T (fourColumns i.left i.right) P).re

theorem pair_size (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (k : ℕ) (q : U ∈ region p S) :
    (pairFrame t z q k).m + 4 = 6*S.n^4 := by
  have v := (band_volume (pairBand t z q k) p.s t.pair.terminal.timed q S.hc
    t.pair.terminal.small (pairFrame t z q k).T).1
  rw [reading_size _ (pairFrame t z q k).T] at v
  exact v

theorem price_marks {P : WordSum S.n} (b : bill t z k q P M) (m : 0 ≤ M) :
    |charge t z k q P| ≤ maximumCost t M := by
  let i := selected t z q k
  let L := pairFrame t z q k
  have h₀ := i.axes.left
  have h₁ := i.axes.right
  have g := four_allowed (pairBand t z q k) h₀ (graph_partner _ h₀) h₁
    (graph_partner _ h₁) i.axes.un ((fieldJ_norm _).trans i.axes.un)
    i.axes.vn ((fieldJ_norm _).trans i.axes.vn)
  have c := wordRead_estimate p.p.le (p.loops _ U q) t.pair.terminal.timed q L.order
    _ g rfl P
  have h := (Complex.re_le_norm L.T.D.det).trans (uniform_det L.order
    ((Nat.le_add_right _ _).trans (pair_size t z k q).le))
  rw [(pair_band t z q k).1] at c
  unfold charge maximumCost
  rw [abs_mul,abs_of_pos S.weight_pos]
  apply mul_le_mul_of_nonneg_left _ S.weight_pos.le
  apply (Complex.abs_re_le_norm _).trans
  refine c.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
    (by positivity)) (determinant_nonnegative L.order)).trans ?_)
  have x : 0 < (S.n:ℝ) := by exact_mod_cast S.hn
  have f (X : ℝ) : X^4*(S.n:ℝ)⁻¹^8*(M*((S.n:ℝ)^4)^2) = X^4*M := by field_simp; ring
  rw [f]
  exact mul_le_mul h (le_add_of_nonneg_left zero_le_one) (by positivity) (Real.exp_pos _).le

#print axioms XuGap.MagneticGrid.Recovered.bill
#print axioms XuGap.MagneticGrid.Recovered.maximumCost
#print axioms XuGap.MagneticGrid.Recovered.maximum_pos
#print axioms XuGap.MagneticGrid.Recovered.charge
#print axioms XuGap.MagneticGrid.Recovered.pair_size
#print axioms XuGap.MagneticGrid.Recovered.price_marks

end XuGap.MagneticGrid.Recovered
end
