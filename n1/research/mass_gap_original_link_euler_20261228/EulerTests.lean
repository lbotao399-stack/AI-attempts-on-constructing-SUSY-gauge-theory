import XuGap.EulerLaw

/-!
# Microscopic fields and their ordered products

The path used on each factor is the very same physical link rotation.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualMicroscopicRowsU01
variable {r : ActualU1FiniteRegulator} {l : Link r.geometry.n} {a : Fin 3}
    {u v : r.gaugeConfig → r.slots → ℂ} {k : ℕ}
    {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}

def LinkRow (r : ActualU1FiniteRegulator) (l : Link r.geometry.n) (a : Fin 3)
    (u : r.gaugeConfig → r.slots → ℂ) : Prop :=
  ∀ j, LinkC1 l a (fun V => u V j)

theorem linkRow_fixed (r : ActualU1FiniteRegulator) (l : Link r.geometry.n)
    (a : Fin 3) (f : r.slots → ℂ) : LinkRow r l a (fun _ => f) :=
  fun _ => linkC1_const _ _ _

theorem linkRow_clover (r : ActualU1FiniteRegulator) (l : Link r.geometry.n)
    (a : Fin 3) (L : CloverLabel r.geometry.n) :
    LinkRow r l a (fun V => cloverTest r V L) := by
  intro j p _
  cases L with
  | current x i α => exact (oneLink_regular l a).currentTest x i α j
  | traceRow x α => exact (oneLink_regular l a).traceTest x α j

theorem linkRows_clover (r : ActualU1FiniteRegulator) (l : Link r.geometry.n)
    (a : Fin 3) (L : Fin k → CloverLabel r.geometry.n) :
    LinkRows r l a (originalCloverRows r L) :=
  fun i => linkRow_clover r l a (L i)

theorem linkRow_equation (r : ActualU1FiniteRegulator) (l : Link r.geometry.n)
    (a : Fin 3) (f : r.slots → ℂ) :
    LinkRow r l a (fun V => r.physicalEquationRow V f) :=
  fun j _ hp => (oneLink_regular l a).equationTest hp _ _ _ j

theorem LinkRows.append (hb : LinkRows r l a B) (hu : LinkRow r l a u)
    (hv : LinkRow r l a v) :
    LinkRows r l a (fun V => appendedRows (B V) (u V) (v V)) := by
  intro i j
  refine Fin.addCases (m := k) (n := 2) ?_ ?_ i
  · intro b
    simp only [appendedRows,Fin.append_left]
    exact hb b j
  intro b
  simp only [appendedRows,Fin.append_right]
  fin_cases b
  · exact hu j
  exact hv j

theorem LinkRows.update (hb : LinkRows r l a B) (j : Fin k) (hu : LinkRow r l a u) :
    LinkRows r l a (fun V => (B V).updateRow j (u V)) := by
  intro i c
  by_cases he : i = j
  · simp only [updateRow_apply,if_pos he]
    exact hu c
  simp only [updateRow_apply,if_neg he]
  exact hb i c

theorem originalLinkEuler_clover_equation (r : ActualU1FiniteRegulator)
    (l : Link r.geometry.n) (a : Fin 3) (L : Fin k → CloverLabel r.geometry.n)
    (f g : r.slots → ℂ) (x : Site r.geometry.n) (ρ σ : Fin 4) (c : Fin 3) :
    originalLinkEuler r l a (fun V => (curvatureCoord V x ρ σ c : ℂ))
      (fun V => appendedRows (originalCloverRows r L V) (r.physicalFieldRow f)
        (r.physicalEquationRow V g)) :=
  originalLinkEuler_of_rows (fun _ _ => ((oneLink_regular l a).curvature x ρ σ c).complex)
    ((linkRows_clover r l a L).append (linkRow_fixed _ _ _ _) (linkRow_equation _ _ _ _))

end XuGap

#print axioms XuGap.linkRow_fixed
#print axioms XuGap.linkRow_clover
#print axioms XuGap.linkRows_clover
#print axioms XuGap.linkRow_equation
#print axioms XuGap.LinkRows.append
#print axioms XuGap.LinkRows.update
#print axioms XuGap.originalLinkEuler_clover_equation
