import TargetBroadOSCore.ActualHalfDisjoinedOSCore432
import TargetBroadOSCore.ActualHalfDisjoinedAlgebraicCarrier432
import TargetBroadOSCore.ActualHalfDisjoinedPeriodBinding432
import TargetBroadOSCore.ActualHalfDisjoinedMotionBinding432
import TargetBroadOSCore.ActualHalfDisjoinedChainRefine432
import TargetBroadOSCore.ActualHalfDisjoinedLongPairs432
import TargetBroadOSCore.ActualHalfDisjoinedShiftContinuity432
import TargetBroadOSCore.ActualHalfDisjoinedSmallCellBound432
import TargetBroadOSCore.ActualHalfDisjoinedChainMixed432
import TargetBroadOSCore.ActualHalfDisjoinedChain432
import TargetBroadOSCore.ActualPrePointPastEmbedding432

/-! Verification client for the 11-module `TargetBroadOSCore` cluster
(Packet 218 Tier 1 + `ActualPrePointPastEmbedding432`).
Checks 15 key exported theorem signatures covering all 11 modules;
`verify.py` dynamically appends axiom queries for every declaration in `declarations.tsv`. -/

set_option autoImplicit false
noncomputable section

namespace BroadOSCoreClient
open Paper Complex Filter TargetReconstruction TargetReconstruction.Periodic
  TargetReconstruction.Periodic.Chain TargetReconstruction.Periodic.Chain.Broad
  TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace BigOperators NNReal

/-! ## 1. `ActualHalfDisjoinedOSCore432` -/

example {V : Type} (W : Word V → ℂ) (refl : Word V → Word V)
    (herm : ∀ u v, HalfDisjoined u → HalfDisjoined v → conj (W (refl v ++ u)) = W (refl u ++ v))
    (positive : ∀ n (c : Fin n → ℂ) (w : Fin n → Word V),
      (∀ i, HalfDisjoined (w i)) → 0 ≤ (∑ i, ∑ j, conj (c i) * c j * W (refl (w i) ++ w j)).re) :
    ∃ (H : Type) (ng : NormedAddCommGroup H),
      letI : NormedAddCommGroup H := ng
      ∃ (ip : InnerProductSpace ℂ H),
        letI : InnerProductSpace ℂ H := ip
        ∃ (_ : CompleteSpace H) (read : (HalfDisjoinedWord (V := V) →₀ ℂ) →ₗ[ℂ] H),
          DenseRange read ∧
          (∀ u v : HalfDisjoinedWord (V := V), ⟪read (.single u 1), read (.single v 1)⟫_ℂ =
            W (refl u.val ++ v.val)) ∧
          (∀ x y, ⟪read x, read y⟫_ℂ = actualHalfPair W refl x y) :=
  actualSelectedHalfDisjoinedCompletion W refl herm positive

example {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : Word V → ℂ) (refl : Word V → Word V)
    (read : (HalfDisjoinedWord (V := V) →₀ ℂ) →ₗ[ℂ] H)
    (hGram : ∀ u v : HalfDisjoinedWord (V := V),
      ⟪read (.single u 1), read (.single v 1)⟫_ℂ = W (refl u.val ++ v.val))
    (hEmpty : HalfDisjoined ([] : Word V)) (hrefl : refl [] = [])
    (hW : W [] = 1) :
    ∃ (Ω : H) (vac : H →L[ℂ] ℂ), ‖Ω‖ = 1 ∧ ‖vac‖ ≤ 1 ∧
      Ω = read (.single ⟨[], hEmpty⟩ 1) ∧
      (∀ w : HalfDisjoinedWord (V := V), vac (read (.single w 1)) = W w.val) :=
  actualHalfDisjoinedVacuumRead W refl read hGram hEmpty hrefl hW

/-! ## 2. `ActualHalfDisjoinedAlgebraicCarrier432` -/

example {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : Word V → ℂ) (refl : Word V → Word V)
    (read : (HalfDisjoinedWord (V := V) →₀ ℂ) →ₗ[ℂ] H)
    (hGram : ∀ u v : HalfDisjoinedWord (V := V),
      ⟪read (.single u 1), read (.single v 1)⟫_ℂ = W (refl u.val ++ v.val)) :
    ∃ vec : Word V → LinearMap.range read,
      (∀ u v, HalfDisjoined u → HalfDisjoined v → ⟪vec u, vec v⟫_ℂ = W (refl u ++ v)) ∧
      Function.Surjective
        (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V := V) => vec w.val)) ∧
      (∀ w : HalfDisjoinedWord (V := V), (vec w.val : H) = read (.single w 1)) :=
  actualHalfReadRangeCarrier W refl read hGram

example {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (vec : Word V → H)
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V := V) => vec w.val))) :
    ∀ ψ : H, ∃ (m : ℕ) (c : Fin m → ℂ) (w : Fin m → Word V),
      (∀ i, HalfDisjoined (w i)) ∧ ψ = ∑ i, c i • vec (w i) :=
  actualFiniteHalfDisjoinedRepresentation vec span

/-! ## 3. `ActualHalfDisjoinedPeriodBinding432` -/

example {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w, Disjoined w → Tendsto (fun i => S i w) atTop (𝓝 (W w))) :
    ∃ (H : Type) (ng : NormedAddCommGroup H),
      letI : NormedAddCommGroup H := ng
      ∃ (ip : InnerProductSpace ℂ H),
        letI : InnerProductSpace ℂ H := ip
        ∃ (_ : CompleteSpace H) (read : (HalfDisjoinedWord (V := V) →₀ ℂ) →ₗ[ℂ] H),
          DenseRange read ∧
          (∀ u v : HalfDisjoinedWord (V := V), ⟪read (.single u 1), read (.single v 1)⟫_ℂ =
            W (actualHalfReflect o u.val ++ v.val)) ∧
          (∀ x y, ⟪read x, read y⟫_ℂ = actualHalfPair W (actualHalfReflect o) x y) :=
  actualHalfCompletionFromPeriods o d S W p lim

/-! ## 4. `ActualHalfDisjoinedMotionBinding432` -/

example {V : Type} (ε : ℝ) (hε : 0 < ε)
    (e : V × Test) (hc : HasCompactSupport e.2)
    (he : ∀ x ∈ tsupport e.2, -ε < x 3 ∧ x 3 < 0) {w : Word V}
    (hw : HalfDisjoined w) :
    HalfDisjoined (e :: Point.move (-ε • e₃) w) :=
  actualHalfAppendSlab ε hε e hc he hw

example {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w, Disjoined w → Tendsto (fun i => S i w) atTop (𝓝 (W w)))
    (a : Space) (ha : a 3 ≤ 0) {u w : Word V}
    (hu : HalfDisjoined u) (hw : HalfDisjoined w) :
    W (actualHalfReflect o (Point.move a u) ++ w) =
      W (actualHalfReflect o u ++ Point.move (-(mirror 3 a)) w) :=
  actualHalfMoveAdjoint o d S W p lim a ha hu hw

/-! ## 5. `ActualHalfDisjoinedChainRefine432` -/

example {V I : Type} [AddCommGroup V] [Module ℂ V] {ω : Word V → ℂ} {X : I → ℝ}
    (s : Words.SmearedLaws ω) (sp : SplitNode) {ρ : ℝ} (hρ : 0 < ρ)
    (n : ℕ) (mid : I → Word V) (t : I → ℝ)
    (ord : ∀ u v : Word V, Disjoined (u ++ v) → Above u → Below v →
      ∀ k, Disjoined (u ++ mid k ++ back (t k) v))
    (H : ∀ u v : Word V, (u ++ v).length = n → Disjoined (u ++ v) → Above u → Below v →
      (∀ p ∈ u ++ v, Near ρ p) → Bd X fun k => ω (u ++ mid k ++ back (t k) v))
    {u v : Word V} (hn : (u ++ v).length = n) (huv : Disjoined (u ++ v)) (hu : Above u)
    (hv : Below v) : Bd X fun k => ω (u ++ mid k ++ back (t k) v) :=
  refine_outer_disjoined s sp hρ n mid t ord H hn huv hu hv

/-! ## 6. `ActualHalfDisjoinedLongPairs432` -/

example {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w, Disjoined w → Tendsto (fun i => S i w) atTop (𝓝 (W w)))
    (w v : Word V) (hw : HalfDisjoined w) (hv : HalfDisjoined v) :
    ∃ B : ℝ, ∀ t : ℝ≥0, ‖W (actualHalfReflect o w ++ Point.move (actualEarlierVector t) v)‖ ≤ B :=
  boundedBroadFromPeriods o d S W p lim w v hw hv

/-! ## 7. `ActualHalfDisjoinedShiftContinuity432` -/

example (r : ℕ) (a : Space) (f : Test) :
    size r (shift a f - f) ≤ ‖a‖ * size (r + 1) f :=
  size_shift_sub r a f

/-! ## 8. `ActualHalfDisjoinedSmallCellBound432` -/

example {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ} {ℓ ρ δ ε : ℝ}
    (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hε : 0 < ε) (heρ : ε ≤ ρ)
    (heδ : ε ≤ δ) (he1 : ε ≤ 1)
    (law : Words.SmearedLaws W) (C : Constants V)
    (bound : ∀ κ c w, InCells ℓ κ c w → ‖W w‖ ≤ C.factors κ c w)
    (A : Finset V) (w : Word V)
    (hw : Disjoined w) (hA : ∀ p ∈ w, p.1 ∈ A)
    (hsep : w.Pairwise (Sep δ)) (small : ∀ p ∈ w, Near ρ p)
    (hq : (w.length + 1) * (4 * ρ) ≤ ℓ) :
    ‖W w‖ ≤ (w.map fun p => factor C ⟨A, ε⟩ * size (C.r A) p.2).prod :=
  smallDisjoinedBound hℓ hρ hε heρ heδ he1 law C bound A w hw hA hsep small hq

/-! ## 9. `ActualHalfDisjoinedChainMixed432` -/

example {V : Type} {W : Word V → ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ) (C : Constants V)
    (cells : ∀ κ c w, Disjoined w → InCells ℓ κ c w → ‖W w‖ ≤ C.factors κ c w)
    {κ : Bool → Kind V} (ep : ∀ t, 0 < (κ t).ε ∧ (κ t).ε ≤ 1)
    (sub : (κ false).labels ⊆ (κ true).labels) (eps : (κ true).ε ≤ (κ false).ε)
    {a b : Word V} {O : ℕ → V × Test} {k M : ℕ} (hM : 0 < M)
    (ho : Disjoined (a ++ (List.range k).map O ++ b)) {N B : ℝ} (hN : 0 < N)
    (a1 : ∀ p ∈ a ++ b, p.1 ∈ (κ true).labels)
    (a2 : ∀ p ∈ a ++ b, ∃ n, tsupport p.2 ⊆ Cell ℓ (κ true).ε n)
    (a3 : ∀ p ∈ a ++ b, size (C.r (κ true).labels) p.2 ≤ B)
    (b1 : ∀ i, (O i).1 ∈ (κ false).labels)
    (b2 : ∀ i, ∃ n, tsupport (O i).2 ⊆ Cell ℓ (κ false).ε n)
    (b3 : ∀ i, size (C.r (κ false).labels) (O i).2 ≤ N)
    (b4 : ∀ i, size (C.r (κ true).labels) (O i).2 ≤ B)
    (b5 : ∀ i : ℕ, -cellOf ℓ (tsupport (O i).2) 3 - 1 = ((i / M : ℕ) : ℤ))
    (s1 : (a ++ (List.range k).map O ++ b).Pairwise (Sep (κ true).ε))
    (s2 : ((List.range k).map O).Pairwise (Sep (κ false).ε)) :
    ‖W (a ++ (List.range k).map O ++ b)‖ ≤ (factor C (κ false) * N) ^ ((a ++ b).length + k) *
      max 1 (factor C (κ true) * B / (factor C (κ false) * N)) ^ ((a ++ b).length + (a ++ b).length * M) :=
  mixed_le_disjoined hℓ C cells ep sub eps hM ho hN a1 a2 a3 b1 b2 b3 b4 b5 s1 s2

/-! ## 10. `ActualHalfDisjoinedChain432` -/

example {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}
    (sp : SplitNode) (o : Ops V) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (s : Words.SmearedLaws W) (cells : Words.CellBounded ℓ W) (v : V) :
    ∃ (C₀ : ℝ) (K r : ℕ), 0 ≤ C₀ ∧
      ∀ (m : ℕ) (e : ℝ), 0 < m → ℓ = 2 * m * e → 0 < e → e ≤ 1 → ∀ (g : Test) (b : Space),
        HasCompactSupport g → b 3 = 0 →
        (∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) →
        ∀ u w, Disjoined (u ++ w) → Above u → Below w →
          Grows (C₀ / e ^ K * size r g) fun k => W (u ++ chain o e v g k ++ back (2 * k * e) w) :=
  broadChainNode sp o ℓ hℓ s cells v

/-! ## 11. `ActualPrePointPastEmbedding432` -/

example {V Ht Hb : Type}
    [NormedAddCommGroup Ht] [InnerProductSpace ℂ Ht]
    [NormedAddCommGroup Hb] [InnerProductSpace ℂ Hb] [CompleteSpace Hb]
    (timed : (PastWord (V := V) →₀ ℂ) →ₗ[ℂ] Ht)
    (broad : Word V → Hb)
    (dense : DenseRange timed)
    (same : ∀ u v : PastWord (V := V),
      ⟪timed (.single u 1), timed (.single v 1)⟫_ℂ = ⟪broad u.val, broad v.val⟫_ℂ) :
    ∃ J : Ht →ₗᵢ[ℂ] Hb, ∀ w : PastWord (V := V),
      J (timed (.single w 1)) = broad w.val :=
  actualPastWordEmbedding timed broad dense same

example {V Ht Hb : Type}
    [NormedAddCommGroup Ht] [InnerProductSpace ℂ Ht] [CompleteSpace Ht]
    [NormedAddCommGroup Hb] [InnerProductSpace ℂ Hb]
    (timed : (PastWord (V := V) →₀ ℂ) →ₗ[ℂ] Ht)
    (B : Word V → Prop)
    (broad : Word V → Hb)
    (denseBroad : DenseRange
      (Finsupp.linearCombination ℂ (fun w : {w : Word V // B w} => broad w.val)))
    (J : Ht →ₗᵢ[ℂ] Hb)
    (hJ : ∀ w : PastWord (V := V), J (timed (.single w 1)) = broad w.val)
    (approx : ∀ w, B w → ∀ ε > 0, ∃ x : Ht, dist (J x) (broad w) < ε) :
    Function.Surjective J :=
  actualPastEmbeddingOnto timed B broad denseBroad J hJ approx

end BroadOSCoreClient
end
