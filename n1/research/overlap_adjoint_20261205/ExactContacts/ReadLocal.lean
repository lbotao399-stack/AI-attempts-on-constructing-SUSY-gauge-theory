import ExactContacts.SiteBox

/-!
# Dependence of transported curvatures on the fixed local set of links
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {x y : Site n} {m : ℕ} {U V : Config n}

def Agree (k : ℕ) (x : Site n) (U V : Config n) := ∀ l ∈ region x k, U l = V l

theorem Agree.loop (e : Agree k x U V) (h : Near m x y) (l : List Step)
    (p : m+l.length ≤ k) : holonomy U y l = holonomy V y l := by
  induction l generalizing y m with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons] at p
    have a : Near (m+1) x (move y t) := by
      unfold move
      split
      · exact h.next _
      exact h.previous _
    have b : edge U y t = edge V y t := by
      unfold edge
      rw [e _ (h.at_link (by omega) _),e _ ((h.previous t.1).at_link (by omega) _)]
    rw [holonomy,holonomy,b,ih a (by omega)]

theorem Agree.curvature (e : Agree k x U V) (h : Near m x y) (p : m+4 ≤ k)
    (μ ν : Fin 4) (i : Fin 3) : curvatureCoord U y μ ν i = curvatureCoord V y μ ν i := by
  have a (j : Fin 4) := e.loop h (cloverLeaves μ ν j)
    (by rwa [show (cloverLeaves μ ν j).length = 4 by fin_cases j <;> rfl])
  simp only [curvatureCoord,clover,a]

def jet (U : Config n) (ds : List (Fin 4)) (μ ν : Fin 4) :=
  ds.foldr (colorDiff U) (fun y j => (curvatureCoord U y μ ν j:ℂ))

theorem Agree.jet_value (e : Agree k x U V) (h : Near m x y)
    (ds : List (Fin 4)) (p : m+ds.length+4 ≤ k)
    (μ ν : Fin 4) (i : Fin 3) : jet U ds μ ν y i = jet V ds μ ν y i := by
  induction ds generalizing y i m with
  | nil => exact congrArg Complex.ofReal (e.curvature h (by simpa using p) μ ν i)
  | cons ρ ds ih =>
    rw [List.length_cons] at p
    change colorDiff U ρ (jet U ds μ ν) y i = colorDiff V ρ (jet V ds μ ν) y i
    have w (j) := ih (h.next ρ) (by omega) j
    have z (j) := ih (h.previous ρ) (by omega) j
    simp only [colorDiff,w,z,e _ (h.at_link (by omega) ρ),
      e _ ((h.previous ρ).at_link (by omega) ρ)]

end ExactContacts.Fluctuation
