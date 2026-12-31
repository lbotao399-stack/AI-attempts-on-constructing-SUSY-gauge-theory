import ActualMidpointAssembleCross
import ReflectedFineHaar

/-! Literal same-half hard-two path locality and both packed diagonal
blocks. Fine path tags are proven rather than postulated. -/
namespace Paper.ActualMidpointSameHalf
open Matrix Complex Step18Aux.Boundary
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualPackedColorChannels Paper.ActualMidpointRawBlock
open Paper.ActualMidpointDiagonalBlock Paper.ActualMidpointAssembleCross
noncomputable section
variable {N : ℕ+}

theorem same_half_hard_two_tags (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (x : Lattice N) (i : Fin 4) (hx : midPlus P 3 x)
    (hy : midPlus P 3 (x+unitStep i)) :
    linkTag 3 (fineSite x,i)=.plus ∧
      linkTag 3 (fineSite x+unitStep (N:=N*2) i,i)=.plus := by
  have hx' : (x 3).val<P := hx
  have ha : 2*(x 3).val+1<N.val := by omega
  by_cases hi : i=3
  · subst i
    have hy' : ((x+unitStep 3) 3).val<P := hy
    rw [mid_succ_val (by omega),Nat.mod_eq_of_lt (by omega)] at hy'
    have hb : 2*(x 3).val+2<N.val := by omega
    rw [linkTag_normal (N:=N),linkTag_normal (N:=N),fineSite_val,
      val_shift_normal (N:=N),fineSite_val,Nat.mod_eq_of_lt (by omega)]
    simp [normalTag,ha,hb]
  · rw [linkTag_tanShift (N:=N) 3 i i _ hi,linkTag_tangent (N:=N) 3 i _ hi,
      fineSite_val]
    have hn : 2*(x 3).val+1≠N.val := by omega
    simp [tangentTag,normalTag,ha,hn]

theorem same_half_hard_two (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G G' : BField N 3) (f : PField N 3) (g g' : MField N 3)
    (x : Lattice N) (i : Fin 4) (hx : midPlus P 3 x)
    (hy : midPlus P 3 (x+unitStep i)) :
    fermionLinks (merge G f g) (x,i)=fermionLinks (merge G' f g') (x,i) := by
  obtain ⟨ha,hb⟩ := same_half_hard_two_tags P hP hN x i hx hy
  unfold fermionLinks
  rw [merge_plus _ _ _ _ ha,merge_plus _ _ _ _ ha,
      merge_plus _ _ _ _ hb,merge_plus _ _ _ _ hb]

theorem same_half_spin_block (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G G' : BField N 3) (f : PField N 3) (g g' : MField N 3)
    (p q : HalfSite (N:=N) P) (a b : Fin 3) :
    spinBlock (hermitianWilson (retimedCut P 3) (fermionLinks (merge G f g)))
      p.val q.val a b =
    spinBlock (hermitianWilson (retimedCut P 3) (fermionLinks (merge G' f g')))
      p.val q.val a b := by
  rw [spin_block_formula,spin_block_formula]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · unfold forwardBlock
    by_cases h : p.val+unitStep i=q.val
    · rw [if_pos h,if_pos h,same_half_hard_two P hP hN G G' f g g' p.val i p.property
        (by rw [h]; exact q.property)]
    · simp [h]
  · unfold backwardBlock
    by_cases h : q.val+unitStep i=p.val
    · rw [if_pos h,if_pos h,same_half_hard_two P hP hN G G' f g g' q.val i q.property
        (by rw [h]; exact p.property)]
    · simp [h]

/-- Same-half operator, using the literal mirrored extension merely as a
convenient gauge completion. No dependence on unrelated half field. -/
def physicalHalfH (P : ℕ) (G : BField N 3) (f : PField N 3) :
    Matrix (HalfRow (N:=N) P) (HalfRow (N:=N) P) ℂ :=
  fun p q => hermitianWilson (retimedCut P 3)
    (fermionLinks (merge G f (reflectHalf N 3 f)))
      (p.1.val,p.2.1,p.2.2) (q.1.val,q.2.1,q.2.2)

theorem positive_block (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G : BField N 3) (f g : PField N 3) (p q : HalfRow (N:=N) P) :
    hermitianWilson (retimedCut P 3) (fermionLinks (merge G f (reflectHalf N 3 g)))
      (p.1.val,p.2.1,p.2.2) (q.1.val,q.2.1,q.2.2) = physicalHalfH P G f p q := by
  exact congrFun (congrFun
    (same_half_spin_block P hP hN G G f (reflectHalf N 3 g) (reflectHalf N 3 f)
      p.1 q.1 p.2.2 q.2.2) p.2.1) q.2.1

theorem negative_block (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G : BField N 3) (f g : PField N 3) (p q : HalfRow (N:=N) P) :
    spinConj (spinBlock (hermitianWilson (retimedCut P 3)
      (fermionLinks (merge G f (reflectHalf N 3 g))))
      (midReflect 3 p.1.val) (midReflect 3 q.1.val) p.2.2 q.2.2) p.2.1 q.2.1 =
      -physicalHalfH P G g p q := by
  rw [physical_reflected_diagonal P hP hN,reflect_merge,Matrix.neg_apply]
  exact congrArg Neg.neg (positive_block P hP hN G g f p q)

end
end Paper.ActualMidpointSameHalf
#print axioms Paper.ActualMidpointSameHalf.same_half_hard_two_tags
#print axioms Paper.ActualMidpointSameHalf.positive_block
#print axioms Paper.ActualMidpointSameHalf.negative_block
