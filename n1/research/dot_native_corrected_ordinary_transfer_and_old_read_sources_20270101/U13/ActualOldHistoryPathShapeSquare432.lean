import ActualOldHistoryLiteralFlatProductRead432

/-! Structural path square calculus used only on the actual
explicit old raw/flat physical history constructor. Four
corners keep their own values and lifts; equality is solely
the finite numbered path map, before any physical coefficient. -/
namespace Step17Source.Occupied.Marked
open ActualOldColorPathLiftIso432
noncomputable section
variable {I J K Read:Type}

def ActualOldPathShapeSquare432 {A B C D:ActualCountableColorPath I J Read}
    (r:ActualOldColorPathLiftIso432 A B)(u:ActualOldColorPathLiftIso432 A C)
    (v:ActualOldColorPathLiftIso432 B D)(f:ActualOldColorPathLiftIso432 C D):Prop:=
  ∀i j p,f.shape i j (u.shape i j p)=v.shape i j (r.shape i j p)

namespace ActualOldPathShapeSquare432
variable {A B C D:ActualCountableColorPath I J Read}
variable {r:ActualOldColorPathLiftIso432 A B}{u:ActualOldColorPathLiftIso432 A C}
variable {v:ActualOldColorPathLiftIso432 B D}{f:ActualOldColorPathLiftIso432 C D}

theorem refl(A:ActualCountableColorPath I J Read):ActualOldPathShapeSquare432
    (ActualOldColorPathLiftIso432.refl A) (ActualOldColorPathLiftIso432.refl A)
    (ActualOldColorPathLiftIso432.refl A) (ActualOldColorPathLiftIso432.refl A):=by intro i j p;rfl

theorem scale(h:ActualOldPathShapeSquare432 r u v f)(a b c d:ℂ):
    ActualOldPathShapeSquare432 (r.scale a b) (u.scale a c) (v.scale b d) (f.scale c d):=h

theorem adj(h:ActualOldPathShapeSquare432 r u v f):
    ActualOldPathShapeSquare432 r.adj u.adj v.adj f.adj:=fun i j p=>h j i p

theorem add{A' B' C' D':ActualCountableColorPath I J Read}
    {r':ActualOldColorPathLiftIso432 A' B'}{u':ActualOldColorPathLiftIso432 A' C'}
    {v':ActualOldColorPathLiftIso432 B' D'}{f':ActualOldColorPathLiftIso432 C' D'}
    (h:ActualOldPathShapeSquare432 r u v f)(h':ActualOldPathShapeSquare432 r' u' v' f'):
    ActualOldPathShapeSquare432 (r.add r') (u.add u') (v.add v') (f.add f'):=by
  intro i j p
  cases p with
  | inl p=>exact congrArg Sum.inl (h i j p)
  | inr p=>exact congrArg Sum.inr (h' i j p)

theorem mul{A' B' C' D':ActualCountableColorPath J K Read}
    {r':ActualOldColorPathLiftIso432 A' B'}{u':ActualOldColorPathLiftIso432 A' C'}
    {v':ActualOldColorPathLiftIso432 B' D'}{f':ActualOldColorPathLiftIso432 C' D'}
    (h:ActualOldPathShapeSquare432 r u v f)(h':ActualOldPathShapeSquare432 r' u' v' f'):
    ActualOldPathShapeSquare432 (r.mul r') (u.mul u') (v.mul v') (f.mul f'):=by
  intro i k p
  rcases p with ⟨j,p,q⟩
  exact congrArg (fun z=>⟨j,z⟩) (Prod.ext (h i j p) (h' j k q))

theorem series{A B C D:ℕ→ActualCountableColorPath I J Read}
    {r:∀n,ActualOldColorPathLiftIso432 (A n) (B n)}
    {u:∀n,ActualOldColorPathLiftIso432 (A n) (C n)}
    {v:∀n,ActualOldColorPathLiftIso432 (B n) (D n)}
    {f:∀n,ActualOldColorPathLiftIso432 (C n) (D n)}
    (h:∀n,ActualOldPathShapeSquare432 (r n) (u n) (v n) (f n))(a b c d:ℕ→ℂ):
    ActualOldPathShapeSquare432 (ActualOldColorPathLiftIso432.series r a b)
      (ActualOldColorPathLiftIso432.series u a c) (ActualOldColorPathLiftIso432.series v b d)
      (ActualOldColorPathLiftIso432.series f c d):=by
  intro i j p
  rcases p with ⟨n,p⟩
  exact congrArg (fun q=>⟨n,q⟩) (h n i j p)

theorem pow[DecidableEq I]{A B C D:ActualCountableColorPath I I Read}
    {r:ActualOldColorPathLiftIso432 A B}{u:ActualOldColorPathLiftIso432 A C}
    {v:ActualOldColorPathLiftIso432 B D}{f:ActualOldColorPathLiftIso432 C D}
    (h:ActualOldPathShapeSquare432 r u v f)(n:ℕ):
    ActualOldPathShapeSquare432 (r.pow n) (u.pow n) (v.pow n) (f.pow n):=by
  induction n with
  | zero=>exact refl ActualCountableColorPath.one
  | succ n ih=>exact mul h ih

theorem row{A B C D:ActualCountableColorPath I K Read}
    {r:ActualOldColorPathLiftIso432 A B}{u:ActualOldColorPathLiftIso432 A C}
    {v:ActualOldColorPathLiftIso432 B D}{f:ActualOldColorPathLiftIso432 C D}
    {A' B' C' D':ActualCountableColorPath J K Read}
    {r':ActualOldColorPathLiftIso432 A' B'}{u':ActualOldColorPathLiftIso432 A' C'}
    {v':ActualOldColorPathLiftIso432 B' D'}{f':ActualOldColorPathLiftIso432 C' D'}
    (h:ActualOldPathShapeSquare432 r u v f)(h':ActualOldPathShapeSquare432 r' u' v' f'):
    ActualOldPathShapeSquare432 (r.row r') (u.row u') (v.row v') (f.row f'):=by
  intro i j p
  cases i with
  | inl i=>exact h i j p
  | inr i=>exact h' i j p

end ActualOldPathShapeSquare432
end Step17Source.Occupied.Marked
