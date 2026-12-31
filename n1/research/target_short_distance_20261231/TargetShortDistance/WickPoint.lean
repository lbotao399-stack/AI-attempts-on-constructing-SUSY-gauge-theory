import TargetShortDistance.Layout
import Step22FreeColorKernel

/-! Explicit Wick contractions for literal F-lambda fields on the unit time grid. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

abbrev Two := Space → Space → ℂ

/-- Off the diagonal, together with the exact propagator on the positive time axis. -/
structure Axis (K : Two) (c : ℂ) (d : ℕ) : Prop where
  smooth : ∀ x y, y 3 < x 3 → ContinuousAt (fun u : Space × Space => K u.1 u.2) (x,y)
  timeLaw : ∀ t u : ℝ, u < t → K (t • time) (u • time) = c / ((t-u:ℝ):ℂ)^d

def paired (K : Two) (x : Fin 4 → Space) (i : Fin 3) : ℂ :=
  if i = 0 then K (x 0) (x 1) * K (x 2) (x 3)
  else if i = 1 then K (x 0) (x 2) * K (x 1) (x 3)
  else K (x 0) (x 3) * K (x 1) (x 2)

def free4 (B F : Two) (x : Fin 4 → Space) : ℂ :=
  freeCompositeFour (paired B x) (paired F x)

def free2 (B F : Two) (x : Fin 2 → Space) : ℂ :=
  3 * B (x 0) (x 1) * F (x 0) (x 1)

def slice (i k : Fin 4) : Fin 2 → Space := ![centre i,centre k]

def prediction (b : Fin 4 → Fin 4 → ℂ) : ℂ :=
  b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2

variable {B F : Two} {b f : ℂ}

theorem Axis.grid {K : Two} {c : ℂ} {d : ℕ} (h : Axis K c d) {i k : Fin 4} (e : i < k) :
    K (centre i) (centre k) = c / ((k.val:ℂ) - i.val)^d := by
  have l : (i.val:ℝ) < k.val := by exact_mod_cast e
  rw [centre,centre,h.timeLaw _ _ (by linarith)]
  push_cast
  ring

theorem magnetic (h : Axis B b 4) : paired B centre = fourMagneticProducts b := by
  funext i
  unfold paired fourMagneticProducts
  rw [h.grid (show (0:Fin 4) < 1 by decide),h.grid (show (2:Fin 4) < 3 by decide),
    h.grid (show (0:Fin 4) < 2 by decide),h.grid (show (1:Fin 4) < 3 by decide),
    h.grid (show (0:Fin 4) < 3 by decide),h.grid (show (1:Fin 4) < 2 by decide)]
  split_ifs <;> norm_num <;> ring

theorem spin (h : Axis F f 3) : paired F centre = fourSpinProducts f := by
  funext i
  unfold paired fourSpinProducts
  rw [h.grid (show (0:Fin 4) < 1 by decide),h.grid (show (2:Fin 4) < 3 by decide),
    h.grid (show (0:Fin 4) < 2 by decide),h.grid (show (1:Fin 4) < 3 by decide),
    h.grid (show (0:Fin 4) < 3 by decide),h.grid (show (1:Fin 4) < 2 by decide)]
  split_ifs <;> norm_num <;> ring

theorem predict (B F : Two) :
    prediction (fun i k => free2 B F (slice i k)) =
    freeCompositeWick (paired B centre) (paired F centre) := by
  change _ = ∑ p : Fin 3, 9 * (paired B centre p * (if p = 1 then -1 else 1) * paired F centre p)
  simp only [prediction,free2,slice,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.sum_univ_three,paired]
  norm_num [show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  ring

theorem point_defect (m : Axis B b 4) (s : Axis F f 3) (hb : b ≠ 0) (hf : f ≠ 0) :
    free4 B F centre ≠ prediction (fun i k => free2 B F (slice i k)) := by
  rw [predict,free4,magnetic m,spin s]
  exact (actual_free_Flambda_nonWick b f hb hf).2

end
end TargetReconstruction.ShortTest
