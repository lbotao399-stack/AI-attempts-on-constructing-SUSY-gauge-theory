import ChargeLimit.AliasStencil
import ChargeLimit.AliasLaplacian

/-! A four-sector field whose only sources are the two halves of constrained links. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}

def green (j k l : Fin 4) (t : ℝ) (f : Scalar N) :=
  sector j k l t 1 1 f + sector j k l t (-1) 1 f +
    sector j k l t 1 (-1) f + sector j k l t (-1) (-1) f

lemma sector_lap (F : Frame i j k l) (h : Wave j t f) (a : s^2 = 1) (a' : u^2 = 1)
    (hr : 0 ≤ gap s u) (x : Sites N) (b : Bit) :
    lap (sector j k l t s u f) (node x b) =
      if b j then 0 else parity k l s u b * f x :=
  (reduced F h a a' _).trans (along F h hr x b)

lemma lap_add (a b : Scalar N) : lap (a+b) = lap a + lap b := map_add (Whitney.operator N) a b

def live (j k l : Fin 4) (b : Bit) := b j = false ∧ b k = false ∧ b l = false

theorem source (F : Frame i j k l) (h : Wave j t f) (x : Sites N) (b : Bit) :
    lap (green j k l t f) (node x b) = if live j k l b then 4*f x else 0 := by
  simp only [green,lap_add,Pi.add_apply]
  have p : (1:ℝ)^2 = 1 := by norm_num
  have m : (-1:ℝ)^2 = 1 := by norm_num
  rw [sector_lap F h p p (by norm_num [gap]),sector_lap F h m p (by norm_num [gap]),
    sector_lap F h p m (by norm_num [gap]),sector_lap F h m m (by norm_num [gap])]
  cases h₁ : b j <;> cases h₂ : b k <;> cases h₃ : b l <;>
    simp [parity,live,h₁,h₂,h₃]
  ring

lemma fixed (F : Frame i j k l) (h : Wave j t f) (y : Sites (N*2)) :
    green j k l t f (y + unitStep i) = green j k l t f y := by
  have z (s u : ℝ) := (signed h F.ij (off F.ik F.il s u) y).1
  simp only [green,Pi.add_apply,z,one_mul]

end ChargeLimit.AxialSchur
