import PhysicalKeys.Product
import WickJets.Table
import WickJets.UnitPrice

/-! Test the fixed path envelopes on a product of unit balls, with the original path types, lengths and prices. These tests are used only to estimate a multilinear operator. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {Ω X I Y : Type} {N n k : ℕ} {α s q h : ℝ}

def test (A : Entry Ω α) (z : X → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) : Entry X α where
  Path := A.Path
  length := A.length
  bound := A.bound
  len := A.len
  nn := A.nn
  finite := A.finite
  value x p := z x * A.bound p
  controls x p := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (A.nn _)]
    exact mul_le_of_le_one_left (A.nn _) (hz x)

def testPaths (P : Paths Ω α I Y) (v : X → I → Y → ℂ) (hv : ∀ x i y, ‖v x i y‖ ≤ 1) :
    Paths X α I Y :=
  ⟨fun i y => test (P.get i y) (fun x => v x i y) (fun x => hv x i y)⟩

def mass (P : Paths Ω α I Y) : Paths Unit α I Y :=
  testPaths P (fun _ _ _ => 1) (by simp)

theorem test_layer (A : Entry Ω α) (z : X → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (x : X) (r : ℕ) :
    layer (test A z hz) x r =
      z x * layer (test A (fun _ : Unit => 1) (by simp)) () r := by
  rw [layer,layer,← tsum_mul_left]
  apply tsum_congr
  intro p
  exact congrArg (fun v : ℂ => z x * v) (one_mul _).symm

variable (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (v : X → Fin N → Y → ℂ) (p : X → Fin N → Fin N → ℂ)
    (hv : ∀ x i j, ‖v x i j‖ ≤ 1) (hp : ∀ x i j, ‖p x i j‖ ≤ 1)
    (x : X) (i j : Fin N)

theorem test_open [DecidableEq Y] (y : Y) (t : label A C k i) :
    openRead (testPaths A v hv) (testPaths C p hp) k x i y t =
      v x i y * openRead (mass A) (mass C) k () i y t := by
  rcases t with t|(⟨j,z⟩|w)
  · exact test_layer (A.get i y) (fun x => v x i y) (fun a => hv a i y) x t.val
  · by_cases he : y = j
    · subst j
      simp [openRead,Sum.elim,mass,testPaths,test]
    · simp [openRead,Sum.elim,he]
  · simp [openRead,Sum.elim]

theorem test_pair (t : label A C k i) (u : label A C k j) :
    pairRead (testPaths A v hv) (testPaths C p hp) k x i j t u =
      p x i j * pairRead (mass A) (mass C) k () i j t u := by
  rcases t with t|(w|⟨l,z⟩)
  · rcases u with u|u
    · by_cases e : u = t
      · subst u
        simp only [pairRead,Sum.elim,shortTag,if_true]
        exact test_layer (C.get i j) (fun x => p x i j) (fun a => hp a i j) x t.val
      · simp [pairRead,Sum.elim,shortTag,e]
    · simp [pairRead,Sum.elim,shortTag]
  · simp [pairRead,Sum.elim]
  · by_cases he : j = l
    · subst l
      rcases u with u|u
      · by_cases e : u = 0
        · subst u
          simp [pairRead,Sum.elim,shortTag,testPaths,test,mass]
        · simp [pairRead,Sum.elim,shortTag,e]
      · simp [pairRead,Sum.elim,shortTag]
    · simp [pairRead,Sum.elim,he]

end
end XuGap.WickJets
#print axioms XuGap.WickJets.test
#print axioms XuGap.WickJets.testPaths
#print axioms XuGap.WickJets.mass
#print axioms XuGap.WickJets.test_layer
#print axioms XuGap.WickJets.test_open
#print axioms XuGap.WickJets.test_pair
