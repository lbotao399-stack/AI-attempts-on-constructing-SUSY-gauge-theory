import StripBound.Combination

/-! Use the generating reflection only within the inserted word. The two endpoints can be arbitrary. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
variable {l l' : Word} {N M r : ℕ} {A : Finset Label} {h B X R κ : ℝ}
variable {tr : Trajectory} {D : Notes tr} {P : Budget D A}
variable {χ : Renormalization tr} {z₀ : MassLift.Scalar} {σ : Selection χ}
theorem replace_block (q : PointClauses S G o) (c : Compatible G o θ) (w : Word)
    (h : Ordered (u ++ w.map (reflM (fun _ => o.star) 0) ++ v)) :
    Ordered (u ++ w.map (reflM θ 0) ++ v) ∧
      val S (u ++ w.map (reflM θ 0) ++ v) =
        val S (u ++ w.map (reflM (fun _ => o.star) 0) ++ v) := by
  induction w generalizing u with
  | nil => exact ⟨h,rfl⟩
  | cons p w ih =>
    simp only [List.map_cons,List.append_assoc,List.cons_append] at h ⊢
    let j := reflM θ 0 p
    have a := relabel h j.1
    have b := slot_null q a (c p.1)
    obtain ⟨e,f⟩ := ih (u := u ++ [j]) (by
      simp only [List.append_assoc,List.singleton_append]
      exact a)
    simp only [List.append_assoc,List.singleton_append] at e f
    exact ⟨e,f.trans b⟩

theorem represent (q : PointClauses S G o) (c : Compatible G o θ)
    (h : Ordered (u ++ bra o w ++ v)) :
    Ordered (u ++ reflW θ 0 w ++ v) ∧
      val S (u ++ reflW θ 0 w ++ v) = val S (u ++ bra o w ++ v) := by
  simp only [bra,reflW,← List.map_reverse] at h ⊢
  exact replace_block q c _ h

theorem Scheme.identify (c : Scheme P R ε ℓ s M) (q : PointClauses S G o)
    (d : Compatible G o D.θ) (a : Small A R P.r ε p) (hu : Positive u) (hv : Positive v)
    (k : ℕ) :
    Ordered (sweep ℓ (bra o u) (centerWord D.θ p M s ℓ) v k) ∧
    val S (sweep ℓ (bra o u) (centerWord D.θ p M s ℓ) v k) =
      pairing S o (chain D.θ s p (k*M) u) (chain D.θ s p (k*M) v) := by
  have g := a.fits c.small c.inner
  have h := bridge_order (positive_chain hu g D.θ (k*M)) (positive_chain hv g D.θ (k*M)) o
  rw [chain_eq,chain_eq,bra_join,bra_time,c.span] at h
  have e := represent q d h
  rw [train_flip,switches_length,c.span,zero_add] at e
  rw [pairing,chain_eq,chain_eq,bra_join,bra_time,c.span]
  simpa only [sweep,centerWord,List.append_assoc] using e

theorem Scheme.pairs (c : Scheme P R ε ℓ s M) (e : Inputs χ z₀ D)
    (q : PointClauses σ.S G o) (d : Compatible G o D.θ) (a : Small A R P.r ε p)
    (hu : Positive u) (hv : Positive v) (z : EndAt (-ℓ) ℓ (bra o u)) (y : EndAt 0 ℓ v) :
    Dominated (fun b => (rate P R ε ^2)^(b*M)) (fun b =>
      pairing σ.S o (chain D.θ s p (b*M) u) (chain D.θ s p (b*M) v)) := by
  have j := c.identify q d a hu hv
  exact (sweep_bound e σ q c.width _ _ (c.block a) z y (fun k => (j k).1)).congr
    (fun k => (j k).2)

#print axioms StripBound.replace_block
#print axioms StripBound.represent
#print axioms StripBound.Scheme.identify
#print axioms StripBound.Scheme.pairs

end StripBound
end
