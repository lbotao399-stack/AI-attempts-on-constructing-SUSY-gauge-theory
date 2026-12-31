import SectorGap.PointAverage
import Recon.Proof.Swap
import LatticeGap.Nonfree

/-!
# A reflected four-point control at actual Euclidean points

Move the earlier Euclidean time to a positive height. Reflection of
the full pair gives the squared norm of one point vector. The vacuum
coefficient is unchanged by the common imaginary translation.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter Complex GoT LatticeGap LatticeDag.FieldNodes Recon

namespace SectorGap.Point

def axis (x y : ℝ) := ![timePoint x, timePoint y]

def height (x y u : ℝ) := axis u (u + (y - x))

def mirror (x y u : ℝ) : Fin 4 → E4 :=
  Fin.append (fun j : Fin 2 => timePoint (-(height x y u j.rev 0))) (height x y u)

def twice {L : Type} (adj : L → L) (V : Fin 2 → L) : Fin 4 → L :=
  Fin.append (fun j : Fin 2 => adj (V j.rev)) V

variable {x y u : ℝ}

theorem axis_order (xy : x < y) : ∀ i j : Fin 2, i < j → axis x y i 0 < axis x y j 0 := by
  intro i j ij
  fin_cases i <;> fin_cases j <;> norm_num [axis,timePoint] at ij ⊢
  exact xy

theorem positive (xy : x < y) (hu : 0 < u) : height x y u ∈ later 2 := by
  refine ⟨axis_order (by linarith), ?_⟩
  intro j
  fin_cases j <;> simp [height,axis,timePoint] <;> linarith

theorem mirror_order (xy : x < y) (hu : 0 < u) :
    ∀ i j : Fin 4, i < j → mirror x y u i 0 < mirror x y u j 0 := by
  have e : mirror x y u =
      ![timePoint (-(u + (y - x))), timePoint (-u), timePoint u, timePoint (u + (y - x))] := by
    funext i
    fin_cases i <;> simp [mirror,height,axis,Fin.append,Fin.rev,timePoint,Fin.addCases]
  rw [e]
  intro i j ij
  fin_cases i <;> fin_cases j <;> norm_num [timePoint] at ij ⊢ <;> linarith

theorem shifted (x y u : ℝ) :
    euclid (height x y u) = upAll (u - x) (euclid (axis x y)) := by
  funext j μ
  fin_cases j <;> fin_cases μ <;> simp [euclid,upAll,height,axis,timePoint] <;> ring

theorem reflected (x y u : ℝ) :
    euclid (mirror x y u) =
      Fin.append (fun j : Fin 2 => fun μ => conj (euclid (height x y u) j.rev μ)) (euclid (height x y u)) := by
  funext j
  induction j using Fin.addCases (m := 2) (n := 2) with
  | left i =>
    funext μ
    simp only [mirror,euclid,Fin.append_left]
    fin_cases i <;> fin_cases μ <;> simp [height,axis,timePoint,Fin.rev] <;> ring
  | right i =>
    funext μ
    simp only [mirror,euclid,Fin.append_right]

theorem square {T : Theory} (o : Operators T)
    (W : ∀ k : ℕ, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → ℂ)
    (hW : ∀ k V, Continues T V (W k V)) (V : Fin 2 → T.L)
    (xy : x < y) (hu : 0 < u) :
    ‖W 2 V (euclid (axis x y))‖ ^ 2 ≤
      (W 4 (twice T.star V) (euclid (mirror x y u))).re := by
  have core := Recon.Core.of_fields o.fields o.relativity.spectrum
  obtain ⟨κ,hκ⟩ := Recon.heatExists
  obtain ⟨A,hA,_⟩ := Recon.allPointVectors T core κ hκ
  obtain ⟨F,c,f,s⟩ := Recon.boundary T core κ hκ A hA 2 V
  have e := continues_unique (hW 2 V) c
  have hz := Recon.euclid_mem' (axis_order xy)
  have hz' := Recon.euclid_memP (positive xy hu)
  have val : W 2 V (euclid (axis x y)) =
      ⟪(T.Ω : T.H), (A 2 V (euclid (height x y u)) : T.H)⟫_ℂ := by
    rw [e hz, ← s _ hz (u - x), ← shifted, f _ hz']
  have gram := Recon.pointPairing T core κ hκ A hA W hW 2 2 V V _ hz' _ hz'
  rw [val, reflected]
  unfold twice
  have real_part (x : T.H) : (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [← gram, real_part]
  simpa only [o.fields.vacuum_norm, one_mul] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (T.Ω : T.H)
      (A 2 V (euclid (height x y u)) : T.H)) 2

end SectorGap.Point

#print axioms SectorGap.Point.mirror_order
#print axioms SectorGap.Point.reflected
#print axioms SectorGap.Point.square
