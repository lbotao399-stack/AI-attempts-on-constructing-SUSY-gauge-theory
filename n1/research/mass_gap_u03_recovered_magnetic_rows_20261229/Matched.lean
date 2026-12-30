import Recovered.Ratio
import Recovered.Pullback
import Recovered.Coupling

/-! Signed crossed tests on the same two original columns, without a normalization estimate. -/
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
def crossRate (p : PatchChoice) (S : MagneticScales) (d : Caps) (β C : ℝ) :=
  factor S d (toll p S d β C)

def share (p : PatchChoice) (S : MagneticScales) (d : Caps) (β C ρ θ l : ℝ) :=
  (crossRate p S d β C-θ)*(ρ*(linkMeasure S.n).real (region p S)*l)

def consistent (t : Scale p S d a r J D e W) (Z : Motion d S.n a) (k : ℕ) (β C : ℝ)
    (w : Config S.n → ℝ) (L : Micro S) (T : Chain L.side S.n) (ρ θ : ℝ) :=
  coupled (linkMeasure S.n) (region p S) (readings t Z k β C w)
    (atTerminal T (L.pair (3^p.j))) (pulled (L:=L) p T) ρ (crossRate p S d β C) θ

theorem share_pos (h : θ < crossRate p S d β C) (u : 0 < ρ) (v : 0 < l) :
    0 < share p S d β C ρ θ l :=
  mul_pos (sub_pos.mpr h) (mul_pos (mul_pos u
    (patch_positive _ (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr S.hn)) _))) v)

theorem undivided (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W) (pβ : 0 ≤ β)
    (v : visits p L T l) (b : 0 ≤ l) (h : θ ≤ crossRate p S d β C)
    (c : consistent s.scale Z k β C w L T ρ θ) :
    share p S d β C ρ θ l * L.vac.compensated ≤ (L.pair (3^p.j)).compensated := by
  have e : 0 ≤ L.vac.compensated := by
    rw [←terminal_original T]
    exact integral_nonneg (terminal_sign T _)
  have x := coupled_gain (terminal_integrable T _) (pulled_int (L:=L) p T)
    (terminal_sign T _) v (mul_nonneg e b) (comparison_price s pβ) h c
  rw [terminal_original] at x
  unfold share crossRate
  exact le_trans (le_of_eq (by ring)) x

theorem relative (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W) (pβ : 0 ≤ β)
    (a₀ : 0 < L.vac.integral) (v : visits p L T l)
    (u : 0 < ρ) (b : 0 < l) (h : θ < crossRate p S d β C)
    (c : consistent s.scale Z k β C w L T ρ θ) :
    0 < share p S d β C ρ θ l ∧
    share p S d β C ρ θ l ≤ L.quotient (3^p.j) := by
  rw [←micro_quotient]
  exact ⟨share_pos h u b,(le_div_iff₀ (mul_pos (Real.exp_pos _) a₀)).mpr
    (undivided s pβ v b.le h.le c)⟩

#print axioms XuGap.MagneticGrid.Recovered.crossRate
#print axioms XuGap.MagneticGrid.Recovered.share
#print axioms XuGap.MagneticGrid.Recovered.consistent
#print axioms XuGap.MagneticGrid.Recovered.share_pos
#print axioms XuGap.MagneticGrid.Recovered.undivided
#print axioms XuGap.MagneticGrid.Recovered.relative

end XuGap.MagneticGrid.Recovered
end
