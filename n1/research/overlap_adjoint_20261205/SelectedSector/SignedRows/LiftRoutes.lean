import SignedRows.RoutedMatrices

/-! A line and its genuine product defect admit endpoint walks on the native links. For the subtraction the second walk uses the sum of the lifted displacements. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]
variable {Ω I J K : Type} {α : ℝ} {U : Ω → Config m}
  {X : I → Site m} {Y : J → Site m} {Z : K → Site m}
  {A B : Paths Ω α I J} {C : Paths Ω α J K}

variable {δ : ℝ} {x y z : Site m}

theorem route_line (F : LiftKernel α) (e : F.endsAt x y) (i j : Fin 3) :
    routed U x y (F.line U x i j) := by
  intro v
  by_cases h : F.coeff v = 0
  · exact Or.inl fun u => by simp only [LiftKernel.line,h,zero_mul]
  exact Or.inr ⟨canonicalRoute v,canonicalRoute v,e v h,e v h,le_rfl,le_rfl,fun u w k =>
    congrArg (F.coeff v * ·) (actualRouteEntryReads (U u) (U w) x _ i j
      (fun l hl => k l (List.mem_append_left _ hl)))⟩

theorem route_defect (F G : LiftKernel α) (e : F.endsAt x y) (f : G.endsAt y z)
    (h : WeakChart U δ) (i j : Fin 3) : routed U x z (F.defect G h x i j) := by
  rintro ⟨v,w⟩
  by_cases a : F.coeff v = 0
  · exact Or.inl fun u => by simp only [LiftKernel.defect,actualProductDefect,a,zero_mul]
  by_cases b : G.coeff w = 0
  · exact Or.inl fun u => by simp only [LiftKernel.defect,actualProductDefect,b,mul_zero,zero_mul]
  refine Or.inr ⟨canonicalRoute v ++ canonicalRoute w,canonicalRoute (v+w),
    by rw [endSigned_append,e v a,f w b], by rw [composed_site,e v a,f w b],?_,?_,
    fun u t k => actualProductReadDetermines (U u) (U t) x v w _ _ i j k⟩
  · simp only [LiftKernel.defect,steps,List.length_append,Nat.cast_add,le_refl]
  · have le : (canonicalRoute (v+w)).length ≤
        (canonicalRoute v).length + (canonicalRoute w).length := by
      rw [canonicalRoute_length,canonicalRoute_length,canonicalRoute_length,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => Int.natAbs_add_le (v i) (w i))
    simp only [LiftKernel.defect,steps]
    exact_mod_cast le

theorem route_lines (F : LiftTable α X Y) :
    routes U (fun i => X i.1) (fun j => Y j.1) (F.lines U) :=
  fun i j => route_line _ (F.edge i.1 j.1) i.2 j.2

theorem route_errors [Fintype J] (F : LiftTable α X Y) (G : LiftTable α Y Z)
    (h : WeakChart U δ) :
    routes U (fun i => X i.1) (fun k => Z k.1) (F.error G h) :=
  fun i k => routed.collect (fun j => route_defect _ _ (F.edge i.1 j) (G.edge j k.1)
    h i.2 k.2) (hasSum_fintype _).summable

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.route_line
#print axioms XuGap.SignedRows.route_defect
#print axioms XuGap.SignedRows.route_lines
#print axioms XuGap.SignedRows.route_errors
