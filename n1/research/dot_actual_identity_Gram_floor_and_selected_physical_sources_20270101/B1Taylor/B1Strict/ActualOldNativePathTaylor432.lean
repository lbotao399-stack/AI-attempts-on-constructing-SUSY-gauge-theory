import ActualOldNativePhysicalBackwardNewton432

/-! Truncated finite translation product along an arbitrary ordered
path. Each factor is identity plus its genuine translation
difference. A mixed-order remainder is bounded by the length
to the order, using only actual subpath evaluation points.
This retains total order, not a per-coordinate tensor truncation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851

variable {A:Type}
def actualOldPathPoint432(s:A→LiftVector)(r:LiftVector)(p:List A):LiftVector:=
  r+(p.map s).sum

def actualOldPathDiff432(s:A→LiftVector)(μ:A)(f:LiftVector→ℝ)(r:LiftVector):ℝ:=
  f (r+s μ)-f r

def actualOldPathOrderedDiff432(s:A→LiftVector):List A→(LiftVector→ℝ)→LiftVector→ℝ
  | [],f=>f
  | μ::rest,f=>actualOldPathDiff432 s μ (actualOldPathOrderedDiff432 s rest f)

theorem actualOldPathOrderedAppend432(s:A→LiftVector)(p q:List A)(f:LiftVector→ℝ):
    actualOldPathOrderedDiff432 s p (actualOldPathOrderedDiff432 s q f)=
      actualOldPathOrderedDiff432 s (p++q) f:=by
  induction p with
  | nil=>rfl
  | cons μ p ih=>simp only [actualOldPathOrderedDiff432,List.cons_append,ih]

def actualOldPathTaylorPoly432(s:A→LiftVector):List A→ℕ→(LiftVector→ℝ)→LiftVector→ℝ
  | _,0,_,_=>0
  | [],_+1,f,r=>f r
  | μ::rest,k+1,f,r=>
    actualOldPathTaylorPoly432 s rest (k+1) f r+
      actualOldPathTaylorPoly432 s rest k (actualOldPathDiff432 s μ f) r

theorem actualOldPathPointCons432(s:A→LiftVector)(r:LiftVector)(μ:A)(p:List A):
    actualOldPathPoint432 s r (μ::p)=actualOldPathPoint432 s r p+s μ:=by
  simp [actualOldPathPoint432,add_left_comm,add_comm]

theorem actualOldPathTaylorRemainder432(s:A→LiftVector)(p:List A)(P:ℕ)
    (f:LiftVector→ℝ)(r:LiftVector)(B:ℝ)(hB:0≤B)
    (hD:∀q:List A,List.Sublist q p→∀d:List A,d.length=P→
      |actualOldPathOrderedDiff432 s d f (actualOldPathPoint432 s r q)|≤B):
    |f (actualOldPathPoint432 s r p)-actualOldPathTaylorPoly432 s p P f r|≤
      B*(p.length:ℝ)^P:=by
  induction p generalizing P f with
  | nil=>
    cases P with
    | zero=>simpa [actualOldPathTaylorPoly432,actualOldPathOrderedDiff432] using hD [] (List.Sublist.refl _) [] rfl
    | succ P=>simp [actualOldPathTaylorPoly432,actualOldPathPoint432]
  | cons μ p ih=>
    cases P with
    | zero=>
      simpa [actualOldPathTaylorPoly432,actualOldPathOrderedDiff432] using (hD (μ::p) (List.Sublist.refl _) [] rfl)
    | succ P=>
      have h0:=ih (P+1) f (fun q hq d hd=>hD q (List.Sublist.cons μ hq) d hd)
      have h1:=ih P (actualOldPathDiff432 s μ f) (fun q hq d hd=>by
        have he:actualOldPathOrderedDiff432 s d (actualOldPathDiff432 s μ f)=
            actualOldPathOrderedDiff432 s (d++[μ]) f:=
          actualOldPathOrderedAppend432 s d [μ] f
        rw [he]
        exact hD q (List.Sublist.cons μ hq) (d++[μ]) (by simp [hd]))
      have he:f (actualOldPathPoint432 s r (μ::p))-actualOldPathTaylorPoly432 s (μ::p) (P+1) f r=
          (f (actualOldPathPoint432 s r p)-actualOldPathTaylorPoly432 s p (P+1) f r)+
          (actualOldPathDiff432 s μ f (actualOldPathPoint432 s r p)-
           actualOldPathTaylorPoly432 s p P (actualOldPathDiff432 s μ f) r):=by
        rw [actualOldPathPointCons432,actualOldPathTaylorPoly432]
        unfold actualOldPathDiff432
        ring
      rw [he]
      calc
        _≤|f (actualOldPathPoint432 s r p)-actualOldPathTaylorPoly432 s p (P+1) f r|+
            |actualOldPathDiff432 s μ f (actualOldPathPoint432 s r p)-
             actualOldPathTaylorPoly432 s p P (actualOldPathDiff432 s μ f) r|:=abs_add_le _ _
        _≤B*(p.length:ℝ)^(P+1)+B*(p.length:ℝ)^P:=add_le_add h0 h1
        _=B*((p.length:ℝ)^P*((p.length:ℝ)+1)):=by rw [pow_succ]; ring
        _≤B*(((p.length:ℝ)+1)^(P+1)):=by
          apply mul_le_mul_of_nonneg_left _ hB
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
        _=B*((μ::p).length:ℝ)^(P+1):=by simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPathOrderedAppend432
#print axioms Step17Source.Occupied.Marked.actualOldPathTaylorRemainder432
