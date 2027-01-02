import MomentSelection
import ConnectedSector

/-! # Which connected blocks can occur in a physical mixed correlation? -/
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
namespace Paper.Occupied
open OrderedCumulants Reflection Finset Filter
open scoped Topology
noncomputable section
variable {N : ℕ+} {k : ℕ}

theorem connected_restrict (odd : Fin k → Prop) (M L : Finset (Fin k) → ℂ)
    (I : Finset (Fin k)) (h : ∀ J ⊆ I, M J = L J) :
    connected odd M I = connected odd L I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    conv_lhs => rw [connected]
    conv_rhs => rw [connected]
    split
    · rw [h I Subset.rfl]
      congr 1
      refine Finset.sum_congr rfl fun π _ => congrArg (sign odd π * ·)
        (Finset.prod_congr rfl fun J hj => ?_)
      split
      · rename_i hJ
        exact ih J ⟨π.subset hj,fun e => hJ.not_ge (card_le_card e)⟩
          (fun A ha => h A (ha.trans (π.subset hj)))
      · rfl
    · rfl

variable (a β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (hZ : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0)
    (l : Fin k → Field) (u : Fin k → Space → ℂ)
    (h : ∀ U : GaugeField (N*2), wilsonWeight β w U ≠ 0 →
      Regular (fermionLinks U) ∧ ∃ z : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*z)
    (hd : ∀ i j y, u i y ≠ 0 → u j y ≠ 0 → i = j)

include hZ in
theorem connected_odd_statistics (I : Finset (Fin k))
    (hi : Odd (∑ i ∈ I, if fieldParity (l i) then (1 : ℕ) else 0)) :
    connected (fun i => (l i).fermionic) (moment (N:=N) a β w Z l u) I = 0 :=
  connected_sector _ _ (fun i => if fieldParity (l i) then 1 else 0) (moment_odd_statistics a β w Z hZ l u) I hi

include hZ h hd in
theorem connected_odd_chiral (I : Finset (Fin k))
    (hI : ∀ i ∈ I, ¬ (l i).fermionic) (hi : Odd I.card) :
    connected (fun i => (l i).fermionic) (moment (N:=N) a β w Z l u) I = 0 := by
  let b (i : Fin k) := match l i with
    | .bilinear t => t
    | .strength _ _ _ => false
  have he (i : Fin k) (hi : i ∈ I) : l i = Field.bilinear (b i) := by
    have hf := hI i hi
    unfold b
    cases e : l i with
    | bilinear t => rfl
    | strength r s t => rw [e] at hf; exact (hf trivial).elim
  let m := moment (N:=N) a β w Z (fun j => .bilinear (b j)) u
  refine (connected_restrict _ _ m I ?_).trans ?_
  · intro J hj
    have eq : (fun j => l (J.orderEmbOfFin rfl j)) =
        (fun j => Field.bilinear (b (J.orderEmbOfFin rfl j))) :=
      funext fun j => he _ (hj (J.orderEmbOfFin_mem _ j))
    unfold m moment subword
    rw [eq]
  · refine connected_sector _ _ (fun _ => 1) ?_ I (by simpa using hi)
    intro J hj
    exact moment_odd_chiral a β w h Z (fun _ _ _ _ => hZ _ _ (by simp [Field.fermionic]))
      b u hd J (by simpa using hj)

include hZ h hd

theorem connected_physical_support (I : Finset (Fin k)) (hI : I.Nonempty)
    (hn : connected (fun i => (l i).fermionic) (moment (N:=N) a β w Z l u) I ≠ 0) :
    2 ≤ I.card ∧
    Even (∑ i ∈ I, if fieldParity (l i) then (1 : ℕ) else 0) ∧
    ((∀ i ∈ I, ¬ (l i).fermionic) → Even I.card) := by
  have hf : Even (∑ i ∈ I, if fieldParity (l i) then (1 : ℕ) else 0) :=
    Nat.not_odd_iff_even.mp fun ho => hn (connected_odd_statistics a β w Z hZ l u I ho)
  have hc : (∀ i ∈ I, ¬ (l i).fermionic) → Even I.card := fun hi =>
    Nat.not_odd_iff_even.mp fun ho => hn (connected_odd_chiral a β w Z hZ l u h hd I hi ho)
  refine ⟨?_,hf,hc⟩
  by_contra hn'
  have hp : 0 < I.card := Finset.card_pos.mpr hI
  obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (show I.card = 1 by omega)
  by_cases hj : (l j).fermionic
  · rw [Finset.sum_singleton,if_pos ((fieldParity_iff _).mpr hj)] at hf
    simp at hf
  · have hu := hc (by simpa using hj)
    simp at hu

/-- Exact expansion of the physical moment. The original Koszul signs are kept
even for mixed words with two or more fermionic insertions per block. -/
theorem lattice_physical_sectors (hk : 0 < k) :
    latticeCorrelation (N:=N) a β w Z l (fun x => ∏ i, u i (x i)) =
      ∑ π : Finpartition (univ : Finset (Fin k)) with
        ∀ J ∈ π.parts, 2 ≤ J.card ∧
          Even (∑ i ∈ J, if fieldParity (l i) then (1 : ℕ) else 0) ∧
          ((∀ i ∈ J, fieldParity (l i) = false) → Even J.card),
        sign (fun i => (l i).fermionic) π *
        ∏ J ∈ π.parts, connected (fun i => (l i).fermionic) (moment (N:=N) a β w Z l u) J := by
  rw [lattice_expand a β w Z l u hk]
  symm
  refine Finset.sum_filter_of_ne fun π _ hπ J hj => ?_
  have he := connected_physical_support a β w Z hZ l u h hd J (π.nonempty_of_mem_parts hj)
    (by intro hz; exact hπ (by rw [Finset.prod_eq_zero hj hz,mul_zero]))
  exact ⟨he.1,he.2.1,fun hb => he.2.2 (fun i hi hfi => by
    have e := (fieldParity_iff _).mpr hfi
    rw [hb i hi] at e
    contradiction)⟩

end
end Paper.Occupied
