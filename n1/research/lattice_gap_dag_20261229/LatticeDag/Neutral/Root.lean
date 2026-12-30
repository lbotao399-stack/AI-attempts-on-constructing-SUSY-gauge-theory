import LatticeDag.Neutral.Shift
import LatticeDag.XiSymmetry

/-! **`NeutralExpansion` from the expansion with prescribed orders.** -/

noncomputable section

open scoped ComplexConjugate SchwartzMap InnerProductSpace Topology
open Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi MeasureTheory
open LatticeDag LatticeDag.Ring

namespace LatticeDag.NeutralExp

variable (P : Programme)

/-- Each field has mean value zero in the limit theories. Source: [OA Chiral ring relation §1: "All fields are centered."] -/
def Centered : Prop := ∀ s, ∀ ω : Word (P.limit s).T.L → ℂ, EuclideanOf _ ω →
  ∀ (V : (P.limit s).T.L) (f : Test), HasCompactSupport f → ω [(V, f)] = 0

/-- `EuclideanExpansion` with the clause that the fields are centered. -/
def EuclideanExpansionCentered : Prop := ∀ s, EnergyZero (P.limit s).T →
  ∃ ω : Word (P.limit s).T.L → ℂ, Separated _ ω ∧
    (∀ (V : (P.limit s).T.L) (f : Test), HasCompactSupport f → ω [(V, f)] = 0) ∧
    ∀ n m q, Even (n + m + q) → n + m < q + 2 →
      ∃ K : Kernel (P.limit s).T n m, K.order = q ∧ K.Euclidean ω ∧ K.Energy

variable {P}

/-- The mean values are subtracted on the lattice, and the limit theory has the limits of the lattice. -/
theorem centered_of_tie (tie : P.Tie) : Centered P := by
  intro s ω hω V f hf
  obtain ⟨V, rfl⟩ := tie.onto s V
  obtain ⟨W, hW, e⟩ := hω 0 ![(P.limit s).read V]
  have tor : TimeOrdered ![f] := ⟨fun i => by fin_cases i; exact hf, fun i j h => by omega⟩
  have e1 := e _ tor
  have e2 : (List.ofFn fun j : Fin (0 + 1) => (![(P.limit s).read V] j, (![f] : Fin 1 → Test) j)) = [((P.limit s).read V, f)] := by
    simp [List.ofFn_succ]
  rw [e2] at e1
  have hV : (fun j : Fin 1 => (P.limit s).read ((![V] : Fin 1 → Label) j)) = ![(P.limit s).read V] := by
    funext j; fin_cases j; rfl
  have c := tie.continues s 1 ![V]
  rw [hV] at c
  have same (x : Fin (0 + 1) → E4) : W (euclid x) = (P.limit s).W 1 ![V] (euclid x) :=
    continues_unique_euclid hW c fun i j h => by omega
  simp only [same] at e1
  rw [e1]
  refine (tie.euclidean s 0 ![V] ![f] tor).symm.trans ?_
  have zero (i N : ℕ) : P.R.corr i N ![V] ![f] = 0 := by
    have := Xi.corrA_single (P := P) i N V f
    rwa [show [(V, f)] = List.ofFn fun j : Fin 1 => ((![V] : Fin 1 → Label) j, (![f] : Fin 1 → Test) j) by simp [List.ofFn_succ],
      Xi.corrA_ofFn] at this
  obtain ⟨box, hb⟩ := s.limit
  obtain ⟨h1, h2⟩ := hb _ ![V] ![f] tor
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [h1] with i hi
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun N => (zero _ _).symm) hi

theorem centered_of_clause (h : EuclideanExpansion P) (c : Centered P) : EuclideanExpansionCentered P := by
  intro s e
  obtain ⟨ω, hω, k⟩ := h s e
  exact ⟨ω, hω, c s ω hω.of, k⟩

theorem neutralExpansion_of_centered (h : EuclideanExpansionCentered P) (fo : P.FieldOperators) (lr : P.LorentzRestored)
    (mu : P.CurrentMultiplet) (inj : ∀ s, EnergyZero (P.limit s).T → FieldInjective (P.limit s).T)
    (pp : PointProducts P) (pc : PairConstant P) : NeutralExpansion P := by
  intro s e ch hc
  obtain ⟨ω, hω, cent, k⟩ := h s e
  obtain ⟨K, ho, hK, hE⟩ := k 6 6 12 (by decide) (by norm_num)
  obtain ⟨ξ, tw⟩ := pc s e
  have b : Base (P.limit s).T :=
    { toLabelSpaces := (fo s).1, toLabelRotations := (lr s e).1, toFields := (fo s).2
      spectrum := (lr s e).2.spectrum, field_injective := inj s e }
  obtain ⟨S, hS, A⟩ := neutral_of_kernel b (mu s e) hc hω.of hω.rules.one cent tw (pp s e).2 K ho hK hE
  refine ⟨S, fun G hG x y l => ?_, A⟩
  obtain ⟨G', hG', eG⟩ := tw
  rw [hS, ← eG x y l]
  refine continues_unique_euclid hG' hG fun i j h => ?_
  fin_cases i <;> fin_cases j <;> simp at h
  exact l

/-- **`NeutralExpansion` follows from the leaf `EuclideanExpansion`** and the nodes before it. -/
theorem neutralExpansion_of_leaves (h : EuclideanExpansion P) (tie : P.Tie) (fo : P.FieldOperators) (lr : P.LorentzRestored)
    (mu : P.CurrentMultiplet) (inj : ∀ s, EnergyZero (P.limit s).T → FieldInjective (P.limit s).T)
    (pp : PointProducts P) (pc : PairConstant P) : NeutralExpansion P :=
  neutralExpansion_of_centered (centered_of_clause h (centered_of_tie tie)) fo lr mu inj pp pc

end LatticeDag.NeutralExp

#print axioms LatticeDag.NeutralExp.centered_of_tie
#print axioms LatticeDag.NeutralExp.neutralExpansion_of_centered
#print axioms LatticeDag.NeutralExp.neutralExpansion_of_leaves
