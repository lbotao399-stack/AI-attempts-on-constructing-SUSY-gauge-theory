import StatisticsSelection

/-! # Statistics and discrete chiral symmetry on all ordered subwords -/
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
namespace Paper.Occupied
open Reflection ConnectedCutoff OrderedCumulants
noncomputable section
variable {N : ℕ+} {k : ℕ}

theorem subword_statistics (l : Fin k → Field) (I : Finset (Fin k)) :
    (List.ofFn fun i => l (I.orderEmbOfFin rfl i)).countP fieldParity =
      ∑ i ∈ I, if fieldParity (l i) then (1 : ℕ) else 0 := by
  have h (s : List Field) : s.countP fieldParity =
      (s.map fun x => if fieldParity x then (1 : ℕ) else 0).sum := by
    induction s with
    | nil => simp
    | cons p s ih => rw [List.countP_cons,ih,List.map_cons,List.sum_cons,add_comm]
  rw [h,List.map_ofFn,List.sum_ofFn]
  conv_rhs => arg 1; rw [← I.image_orderEmbOfFin_univ rfl]
  rw [Finset.sum_image (I.orderEmbOfFin rfl).injective.injOn]
  rfl

theorem moment_odd_statistics (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (hZ : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0)
    (l : Fin k → Field) (u : Fin k → Space → ℂ) (I : Finset (Fin k))
    (hi : Odd (∑ i ∈ I, if fieldParity (l i) then (1 : ℕ) else 0)) :
    moment (N:=N) a β c Z l u I = 0 := by
  rw [← subword_statistics l I] at hi
  unfold moment subword
  exact lattice_odd_statistics (N:=N) a β c Z hZ _ hi
    (fun x => ∏ i, u (I.orderEmbOfFin rfl i) (x i))

theorem moment_odd_chiral (a β : ℝ) (w : SU2 → ℝ)
    (h : ∀ U : GaugeField (N*2), wilsonWeight β w U ≠ 0 →
      Regular (fermionLinks U) ∧ ∃ z : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*z)
    (Z : Matrix Field Field ℂ) (hZ : ∀ b i j α, Z (.bilinear b) (.strength i j α) = 0)
    (l : Fin k → Bool) (u : Fin k → Space → ℂ)
    (hd : ∀ i j y, u i y ≠ 0 → u j y ≠ 0 → i = j)
    (I : Finset (Fin k)) (hi : Odd I.card) :
    moment (N:=N) a β w Z (fun j => .bilinear (l j)) u I = 0 := by
  unfold moment subword
  refine separated_bilinears_zero (N:=N) β w h a Z hZ hi (fun i => l (I.orderEmbOfFin rfl i))
    (fun x => ∏ i, u (I.orderEmbOfFin rfl i) (x i)) ?_
  intro x hx i j e
  apply (I.orderEmbOfFin rfl).injective
  have hh := Finset.prod_ne_zero_iff.mp hx
  exact hd _ _ _ (hh i (Finset.mem_univ _)) (by dsimp only; rw [e]; exact hh j (Finset.mem_univ _))

end
end Paper.Occupied
