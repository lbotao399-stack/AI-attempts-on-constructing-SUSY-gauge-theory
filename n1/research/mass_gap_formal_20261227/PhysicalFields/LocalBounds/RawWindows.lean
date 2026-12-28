import LocalBounds.OrderedWindows
import LocalBounds.RawOrbit
/-! Restoring the scalar shift in the four-slot table adds at
most one translated single field per product. This also applies
to the two basis rays, even without an orthogonality constraint. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H
open Displace.Terms UniformGradient
variable {g : Generators m} {Λ : Type*} {F : PointFamily m Λ}
    {q : Charges g F.grade} {ℓ : Fin 4 → Λ} {w : Momentum} {v : ℂ}

theorem Compose.window_product (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (ℓ : Fin 4 → Λ) (v : ℂ) (i : Fin 8) :
    windowOrders s (rawProduct q ℓ v w i) := by
  let C (b : Bool) (t : ℝ) (j : ℕ) := siteRead g q.positive (F.point (ℓ (siteTag i b))) j
    (sitePosition w (Real.exp (-t)) b)
  let W (t : ℝ) (j : ℕ) := C false t j * C true t j
  have a : windowOrders s W := window_ordered (q:=q) loc hw hu ℓ i
  have b (u : Bool) : windowOrders s (fun t j => v • C u t j) :=
    window_scalar (window_single g q.positive (F.point (ℓ (siteTag i u)))
      (fun t => sitePosition w (Real.exp (-t)) u)) (fun _ => v) continuous_const
  have eq (t : ℝ) (j : ℕ) : rawProduct q ℓ v w i t j =
      (if siteTag i false = 0 then C false t j + v • 1 else C false t j) *
      (if siteTag i true = 0 then C true t j + v • 1 else C true t j) := by
    unfold rawProduct rawFactor radialScalar
    have hneg : coordinates (-(halfDistance (-t)) • w) =
        sitePosition w (Real.exp (-t)) true := by rw [neg_smul]; rfl
    simp only [hneg]
    by_cases p : siteTag i false = 0 <;> by_cases r : siteTag i true = 0 <;>
      simp only [C,p,r,if_true,if_false] <;> rfl
  have left {E : Type} [Ring E] [Algebra ℂ E] (x y : E) :
      (x + v • 1) * y = x*y + v • y := by rw [add_mul,smul_mul_assoc,one_mul]
  have right {E : Type} [Ring E] [Algebra ℂ E] (x y : E) :
      x * (y + v • 1) = x*y + v • x := by rw [mul_add,mul_smul_comm,mul_one]
  by_cases p : siteTag i false = 0
  · have r : siteTag i true ≠ 0 :=
      (show ∀ k : Fin 8, siteTag k false = 0 → siteTag k true ≠ 0 by decide) i p
    have h : rawProduct q ℓ v w i = fun t j => W t j + v • C true t j := by
      funext t j
      rw [eq,if_pos p,if_neg r]
      exact left (C false t j) (C true t j)
    rw [h]
    exact window_sum a (b true)
  by_cases r : siteTag i true = 0
  · have h : rawProduct q ℓ v w i = fun t j => W t j + v • C false t j := by
      funext t j
      rw [eq,if_neg p,if_pos r]
      exact right (C false t j) (C true t j)
    rw [h]
    exact window_sum a (b false)
  have h : rawProduct q ℓ v w i = W := by
    funext t j
    rw [eq,if_neg p,if_neg r]
  rw [h]
  exact a

theorem Compose.window_radial (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (ℓ : Fin 4 → Λ) (v : ℂ) :
    windowOrders s (rawM q ℓ v w) ∧ windowOrders s (rawN q ℓ v w) := by
  have h := window_product (q:=q) loc hw hu ℓ v
  have c : Continuous (fun t => (halfDistance (-t) : ℂ)) := by unfold halfDistance; fun_prop
  exact ⟨window_scalar (window_sum (window_difference (h 0) (h 1)) (window_sum (h 2) (h 3))) _ c,
    window_scalar (window_difference (h 6) (h 7)) _ c⟩

theorem Compose.radial_equivalence (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (ℓ : Fin 4 → Λ) (v : ℂ) :
    (radialTests s univ (rawM q ℓ v w) ↔
      ∃ (d : ℕ) (B : WilsonWord (OpH)), integerRestored s (rawM q ℓ v w) d B.field) ∧
    (radialTests s {0} (rawN q ℓ v w) ↔ unitRadial s (rawN q ℓ v w)) := by
  obtain ⟨⟨_,_,lim,b⟩,⟨_,_,lim',b'⟩⟩ := window_radial (q:=q) loc hw hu ℓ v
  have cont := fun e he j => raw_radial_continuous q ℓ v w (e:=e) he j
  exact ⟨radial_integer_word q.positive (fun t _ => lim t) b
    (window_measurable lim (fun e he j => (cont e he j).1)),
    radial_unit_word (fun t _ => lim' t) b'
      (window_measurable lim' (fun e he j => (cont e he j).2) 0)⟩

#print axioms XuGap.Compose.window_product
#print axioms XuGap.Compose.window_radial
#print axioms XuGap.Compose.radial_equivalence
end XuGap
