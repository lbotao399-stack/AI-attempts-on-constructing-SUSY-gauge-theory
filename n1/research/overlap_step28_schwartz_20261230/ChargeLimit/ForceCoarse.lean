import ChargeLimit.ForceTileMap

/-! An L² bound for all coarse curvatures by actual fine Wilson action.
The constant is independent of period, subset and placement. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open Haar (Square)
variable {s : Square N} {V : GaugeField N} {U : GaugeField (N*2)}

def coarse (V : GaugeField N) (s : Square N) :=
  chord (plaquette V s.1 s.2.val.1 s.2.val.2)

lemma four (a b c d u v w z : SU2) :
    chord (a*u*a⁻¹*(b*v*b⁻¹)*(c*w*c⁻¹)*(d*z*d⁻¹)) ≤
      chord u + chord v + chord w + chord z := by
  refine (size_mul _ _).trans (add_le_add ((size_mul _ _).trans (add_le_add
    ((size_mul _ _).trans (add_le_add (size_conj u a).le (size_conj v b).le))
    (size_conj w c).le)) (size_conj z d).le)

lemma coarse_le (U : GaugeField (N*2)) (s : Square N) :
    coarse (fermionLinks U) s ≤ ∑ t : Corner, chord (loop (tile (s,t)) U) := by
  rcases s with ⟨x,⟨⟨i,j⟩,h⟩⟩
  obtain ⟨a,b,c,d,q⟩ := loop_split U x i j
  change chord (plaquette (fermionLinks U) x i j) ≤ _
  rw [q]
  refine (four _ _ _ _ _ _ _ _).trans ?_
  simp only [Corner,Fintype.sum_prod_type,Fintype.sum_bool,tile,foot,offset,
    Bool.false_eq_true,↓reduceIte,add_zero,loop]
  exact le_of_eq (by ring)

lemma coarse_sq (U : GaugeField (N*2)) (s : Square N) :
    (coarse (fermionLinks U) s)^2 ≤ 8 * subaction U s := by
  have k : (∑ t : Corner, chord (loop (tile (s,t)) U))^2 ≤
      ((Finset.univ : Finset Corner).card:ℝ) *
        ∑ t : Corner, chord (loop (tile (s,t)) U)^2 :=
    sq_sum_le_card_mul_sum_sq
  refine (pow_le_pow_left₀ (chord_nonneg _) (coarse_le U s) 2).trans (k.trans ?_)
  simp only [← energy_eq,← Finset.mul_sum,subaction,
    show (Finset.univ : Finset Corner).card = 4 from by decide,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem action_lower (U : GaugeField (N*2)) (B : Finset (Square N)) :
    ∑ s ∈ B, (coarse (fermionLinks U) s)^2 ≤ 8 * action U := by
  refine (Finset.sum_le_sum (s:=B) (fun s _ => coarse_sq U s)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (packing U B) (by norm_num)

end ChargeLimit.Force
