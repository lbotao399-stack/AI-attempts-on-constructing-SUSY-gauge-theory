import CarMinors

/-!
# Six signed minors and no extra factorial for the two ordered pairs
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {f : State n} {u v w t : Fields n}

def fourMinors (u v w t x y z r : Fields n) :=
    minorPair u v x y * minorPair w t z r + minorPair w t x y * minorPair u v z r -
    (minorPair u w x y * minorPair v t z r + minorPair v t x y * minorPair u w z r) +
    (minorPair u t x y * minorPair v w z r + minorPair v w x y * minorPair u t z r)

theorem laplace_four (u v w t x y z r : Fields n) :
    ⟪u,x⟫_ℂ * minorTriple v w t y z r -
      (⟪u,y⟫_ℂ * minorTriple v w t x z r -
       (⟪u,z⟫_ℂ * minorTriple v w t x y r - ⟪u,r⟫_ℂ * minorTriple v w t x y z)) =
        fourMinors u v w t x y z r := by
  unfold minorTriple fourMinors minorPair
  ring

theorem strip_four (p : eraseField u f = 0) (q : eraseField v f = 0)
    (a : eraseField w f = 0) (b : eraseField t f = 0) (x y z r : Fields n) :
    strip [u,v,w,t] (insertField x (insertField y (insertField z (insertField r f)))) =
      fourMinors u v w t x y z r • f := by
  rw [strip_cons,erase_insert,erase_three p,←laplace_four]
  simp only [map_sub,map_smul,strip_three q a b,smul_smul,sub_smul]

theorem empty_column (d : Submodule ℂ (Fields n)) (l : List (Fields n))
    (a : ∀ v ∈ l, v ∈ dᗮ) (u : Fields n) (h : u ∈ d) : eraseField u (filled l) = 0 :=
  filled_erase _ _ fun v hv => (d.mem_orthogonal _).mp (a v hv) u h

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.laplace_four
#print axioms XuGap.MagneticGrid.strip_four
#print axioms XuGap.MagneticGrid.empty_column
