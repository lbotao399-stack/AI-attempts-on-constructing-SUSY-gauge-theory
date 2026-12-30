import Recovered.Reverse
import Recovered.Total

/-! An upper estimate on an arbitrary entire nonnegative column from the same local experiment. -/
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
variable {l : ℝ} {m : ℕ}
variable {M : ℝ}
variable {X : Column L}
def reverseShare (t : Scale p S d a r J D e W) (β C M σ η l : ℝ) :=
  (reverseRate t β C M-η)*(σ*(linkMeasure S.n).real (region p S)*l)

def inspected (t : Scale p S d a r J D e W) (Z : Motion d S.n a) (k : ℕ) (β C M : ℝ)
    (w : Config S.n → ℝ) (L : Micro S) (T : Chain L.side S.n)
    (X : Column L) (σ η : ℝ) :=
  coupled (linkMeasure S.n) (region p S) (whole t Z k β C M w)
    (pulled (L:=L) p T) (atTerminal T X) σ (reverseRate t β C M) η

theorem reverse_share_pos (h : η < reverseRate t β C M) (u : 0 < σ) (v : 0 < l) :
    0 < reverseShare t β C M σ η l :=
  mul_pos (sub_pos.mpr h) (mul_pos (mul_pos u
    (patch_positive _ (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr S.hn)) _))) v)

theorem pulled_equal (p : PatchChoice) (T : Chain L.side S.n) :
    (∫ U, pulled (L:=L) p T U ∂linkMeasure S.n) = L.vac.compensated :=
  ((flat_law p S).integral_comp' (atTerminal T L.vac)).trans (terminal_original T L.vac)

theorem reverse_undivided (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (pβ : 0 ≤ β) (m : 0 ≤ M)
    (v : ∀ᵐ U ∂linkMeasure S.n, U ∈ region p S →
      X.compensated * l ≤ atTerminal T X U)
    (b : 0 ≤ l) (h : η ≤ reverseRate s.scale β C M)
    (c : inspected s.scale Z k β C M w L T X σ η) :
    reverseShare s.scale β C M σ η l * X.compensated ≤ L.vac.compensated := by
  have e : 0 ≤ X.compensated := by
    rw [←terminal_original T]
    exact integral_nonneg (terminal_sign T _)
  have x := coupled_gain (pulled_int (L:=L) p T) (terminal_integrable T X)
    (fun U => terminal_sign T L.vac (flatMove p S U)) v (mul_nonneg e b)
    (reverse_price s pβ m) h c
  rw [pulled_equal] at x
  unfold reverseShare
  exact le_trans (le_of_eq (by ring)) x

theorem reverse_relative (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (pβ : 0 ≤ β) (m : 0 ≤ M) (a₀ : 0 < L.vac.integral)
    (v : ∀ᵐ U ∂linkMeasure S.n, U ∈ region p S →
      X.compensated * l ≤ atTerminal T X U)
    (u : 0 < σ) (b : 0 < l) (h : η < reverseRate s.scale β C M)
    (c : inspected s.scale Z k β C M w L T X σ η) :
    X.integral / L.vac.integral ≤ 1/reverseShare s.scale β C M σ η l := by
  have f := reverse_undivided s pβ m v b.le h.le c
  have a := reverse_share_pos h u b
  apply (div_le_div_iff₀ a₀ a).mpr
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-L.u))
  rw [one_mul,mul_comm X.integral,mul_left_comm]
  exact f

#print axioms XuGap.MagneticGrid.Recovered.reverseShare
#print axioms XuGap.MagneticGrid.Recovered.inspected
#print axioms XuGap.MagneticGrid.Recovered.reverse_share_pos
#print axioms XuGap.MagneticGrid.Recovered.pulled_equal
#print axioms XuGap.MagneticGrid.Recovered.reverse_undivided
#print axioms XuGap.MagneticGrid.Recovered.reverse_relative

end XuGap.MagneticGrid.Recovered
end
