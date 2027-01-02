import ActualCorrectedUniformLabelMajorantJan02

/-! Equal static prices reenter the same literal countable path iso
through every original positive composition. These are algebraic
source receipts; the actual summed numeric majorants come separately
from original field cap, route telescope and stationary source. -/
namespace Step17Source.Occupied.Marked
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {I J K Read:Type}
namespace ActualColorLabelMajorantJan02

def PriceAgree {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B)
    (p:ActualColorLabelMajorantJan02 A)(q:ActualColorLabelMajorantJan02 B):Prop:=
  ∀i j r,p.price i j r=q.price i j (u.shape i j r)

theorem priceAgree_add {A A' B B':ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B')
    {p:ActualColorLabelMajorantJan02 A}{p':ActualColorLabelMajorantJan02 A'}
    {q:ActualColorLabelMajorantJan02 B}{q':ActualColorLabelMajorantJan02 B'}
    (hp:PriceAgree u p p')(hq:PriceAgree v q q'):
    PriceAgree (u.add v) (p.add q) (p'.add q'):=by
  intro i j r
  rcases r with r|r
  · exact hp i j r
  · exact hq i j r

theorem priceAgree_mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B')
    {p:ActualColorLabelMajorantJan02 A}{p':ActualColorLabelMajorantJan02 A'}
    {q:ActualColorLabelMajorantJan02 B}{q':ActualColorLabelMajorantJan02 B'}
    (hp:PriceAgree u p p')(hq:PriceAgree v q q'):
    PriceAgree (u.mul v) (p.mul q) (p'.mul q'):=by
  intro i k r
  rcases r with ⟨j,r,s⟩
  change p.price i j r*q.price j k s=
    p'.price i j (u.shape i j r)*q'.price j k (v.shape j k s)
  rw [hp i j r,hq j k s]

theorem priceAgree_scale {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B)
    {p:ActualColorLabelMajorantJan02 A}{q:ActualColorLabelMajorantJan02 B}
    (hp:PriceAgree u p q)(c:ℂ):PriceAgree (u.scale c c) (p.scale c) (q.scale c):=by
  intro i j r
  exact congrArg (fun x=>‖c‖*x) (hp i j r)

theorem priceAgree_adj {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B)
    {p:ActualColorLabelMajorantJan02 A}{q:ActualColorLabelMajorantJan02 B}
    (hp:PriceAgree u p q):PriceAgree u.adj p.adj q.adj:=by
  intro j i r
  exact hp i j r

theorem priceAgree_pow [DecidableEq I] {A B:ActualCountableColorPath I I Read}
    (u:ActualOldColorPathLiftIso432 A B)
    {p:ActualColorLabelMajorantJan02 A}{q:ActualColorLabelMajorantJan02 B}
    (hp:PriceAgree u p q)(n:ℕ):PriceAgree (u.pow n) (p.pow n) (q.pow n):=by
  induction n with
  | zero=>intro i j r;rfl
  | succ n ih=>exact priceAgree_mul u (u.pow n) hp ih

theorem priceAgree_series {A B:ℕ→ActualCountableColorPath I J Read}
    (u:∀n,ActualOldColorPathLiftIso432 (A n) (B n))
    (p:∀n,ActualColorLabelMajorantJan02 (A n))(q:∀n,ActualColorLabelMajorantJan02 (B n))
    (hp:∀n,PriceAgree (u n) (p n) (q n))(c:ℕ→ℂ):
    PriceAgree (ActualOldColorPathLiftIso432.series u c c)
      (ActualColorLabelMajorantJan02.series c A p)
      (ActualColorLabelMajorantJan02.series c B q):=by
  intro i j r
  rcases r with ⟨n,r⟩
  exact congrArg (fun x=>‖c n‖*x) (hp n i j r)

theorem priceAgree_row {A A':ActualCountableColorPath I K Read}{B B':ActualCountableColorPath J K Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B')
    {p:ActualColorLabelMajorantJan02 A}{p':ActualColorLabelMajorantJan02 A'}
    {q:ActualColorLabelMajorantJan02 B}{q':ActualColorLabelMajorantJan02 B'}
    (hp:PriceAgree u p p')(hq:PriceAgree v q q'):
    PriceAgree (u.row v) (p.row q) (p'.row q'):=by
  intro i k r
  rcases i with i|i
  · exact hp i k r
  · exact hq i k r

theorem priceAgree_left {A B:ActualCountableColorPath (I⊕J) K Read}
    (u:ActualOldColorPathLiftIso432 A B)
    {p:ActualColorLabelMajorantJan02 A}{q:ActualColorLabelMajorantJan02 B}
    (hp:PriceAgree u p q):PriceAgree u.left p.left q.left:=by
  intro i k r
  exact hp (.inl i) k r

theorem priceAgree_right {A B:ActualCountableColorPath (I⊕J) K Read}
    (u:ActualOldColorPathLiftIso432 A B)
    {p:ActualColorLabelMajorantJan02 A}{q:ActualColorLabelMajorantJan02 B}
    (hp:PriceAgree u p q):PriceAgree u.right p.right q.right:=by
  intro i k r
  exact hp (.inr i) k r

end ActualColorLabelMajorantJan02
end
end Step17Source.Occupied.Marked
