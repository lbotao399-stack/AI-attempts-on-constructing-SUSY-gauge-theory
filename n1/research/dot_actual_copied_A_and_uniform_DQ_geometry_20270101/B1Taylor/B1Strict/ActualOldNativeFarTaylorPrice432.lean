import ActualOldNativeGlobalLiftFourier432

/-! Original Columns §2 long-path deterministic remainder.
Price the unexpanded actual kernel and every exact homogeneous
polynomial term separately. The dimensionless length d/L≥1
absorbs every lower order into the highest requested order. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators

theorem actualOldFarTaylorRemainder432 {A:Type}(s:A→LiftVector)(p:List A)(P:ℕ)
    (f:LiftVector→ℝ)(r:LiftVector)(D B0:ℝ)(C:ℕ→ℝ)(hD:1≤D)(h0:0≤B0)
    (hC:∀k,0≤C k)
    (hK:|f (actualOldPathPoint432 s r p)|≤B0)
    (hPoly:∀k<P,|actualOldPathHomogeneous432 s p k f r|≤C k*D^k):
    |f (actualOldPathPoint432 s r p)-actualOldPathTaylorPoly432 s p P f r|≤
      (B0+∑k∈Finset.range P,C k)*D^P:=by
  rw [actualOldPathTaylorDegreeDecomp432]
  calc
    _≤|f (actualOldPathPoint432 s r p)|+|∑k∈Finset.range P,actualOldPathHomogeneous432 s p k f r|:=abs_sub _ _
    _≤B0+∑k∈Finset.range P,|actualOldPathHomogeneous432 s p k f r|:=
      add_le_add hK (Finset.abs_sum_le_sum_abs _ _)
    _≤B0*D^P+∑k∈Finset.range P,C k*D^P:=by
      apply add_le_add
      · exact le_mul_of_one_le_right h0 (one_le_pow₀ hD)
      · exact Finset.sum_le_sum fun k hk=>
          (hPoly k (Finset.mem_range.mp hk)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.le_of_lt (Finset.mem_range.mp hk))) (hC k))
    _=_:=by rw [←Finset.sum_mul];ring

theorem actualOldFarPathPhasePrice432(p:List Step)(r:LiftVector)(L w:ℝ)(hL:0<L)(hw:0≤w)
    (hr:∀j,|(r j:ℝ)|≤L/2):
    Real.exp ((w/L)*(∑i:Fin 4,|((r+signedNet p) i:ℝ)|))≤
      Real.exp (2*w)*Real.exp (4*w*(p.length:ℝ)/L):=by
  rw [←Real.exp_add,←actualOldSignedPathPoint432]
  apply Real.exp_le_exp.mpr
  have hsum:∑i:Fin 4,|(actualOldPathPoint432 actualOldSignedStepLift432 r p i:ℝ)|≤
      4*(L/2+(p.length:ℝ)):=by
    calc
      _≤∑i:Fin 4,(L/2+(p.length:ℝ)):=Finset.sum_le_sum fun i _=>
        (actualOldSignedPathCoordAbs432 p r i).trans (add_le_add (hr i) le_rfl)
      _=_:=by simp;ring
  have h:=mul_le_mul_of_nonneg_left hsum (div_nonneg hw hL.le)
  exact h.trans_eq (by field_simp [hL.ne'] <;> ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldFarTaylorRemainder432
#print axioms Step17Source.Occupied.Marked.actualOldFarPathPhasePrice432
