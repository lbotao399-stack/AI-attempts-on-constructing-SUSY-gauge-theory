import Step05ActualFirstHeldPathBorelAlgebra432
import ActualOccupiedCountablePhysicalEnds432

/-! Borel individual coefficients of the ACTUAL countable physical
color paths. Lift, reads, weights and original label type fixed
before evaluation. Series Borel is per original path occurrence;
finite truncation only the literal subtype and retains its labels. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
structure ActualFirstHeldCountableColorPath432 (Z I J Read:Type) where
  shape:ActualCountableColorPath I J Read
  coeff:Z→∀i j,shape.Path i j→ActualColorBlock

variable {Z I J K Read:Type*}[MeasurableSpace Z]
namespace ActualFirstHeldCountableColorPath432

def at (A:ActualFirstHeldCountableColorPath432 Z I J Read)(z:Z):ActualCountableColorPath I J Read:=
  {A.shape with coeff:=A.coeff z}

def borel (A:ActualFirstHeldCountableColorPath432 Z I J Read):Prop:=
  ∀i j p a b,Measurable (fun z=>A.coeff z i j p a b)

def const (A:ActualCountableColorPath I J Read):ActualFirstHeldCountableColorPath432 Z I J Read:=
  ⟨A,fun _=>A.coeff⟩

theorem const_at (A:ActualCountableColorPath I J Read)(z:Z):(const A).at z=A:=by cases A;rfl

theorem const_borel (A:ActualCountableColorPath I J Read):borel (Z:=Z) (const A):=by
  intro i j p a b;exact measurable_const

def mul (A:ActualFirstHeldCountableColorPath432 Z I J Read)
    (B:ActualFirstHeldCountableColorPath432 Z J K Read):ActualFirstHeldCountableColorPath432 Z I K Read where
  shape:=A.shape.mul B.shape
  coeff z i k p:=A.coeff z i p.1 p.2.1*B.coeff z p.1 k p.2.2

theorem mul_at (A:ActualFirstHeldCountableColorPath432 Z I J Read)
    (B:ActualFirstHeldCountableColorPath432 Z J K Read)(z:Z):
    (mul A B).at z=(A.at z).mul (B.at z):=rfl

theorem mul_borel (A:ActualFirstHeldCountableColorPath432 Z I J Read)
    (B:ActualFirstHeldCountableColorPath432 Z J K Read)(ha:A.borel)(hb:B.borel):
    (mul A B).borel:=by
  intro i k p a b
  simp only [mul,Matrix.mul_apply]
  exact Finset.measurable_sum _ (fun c _=>(ha i p.1 p.2.1 a c).mul (hb p.1 k p.2.2 c b))

def add (A B:ActualFirstHeldCountableColorPath432 Z I J Read):ActualFirstHeldCountableColorPath432 Z I J Read where
  shape:=A.shape.add B.shape
  coeff z i j p:=Sum.elim (A.coeff z i j) (B.coeff z i j) p

theorem add_at (A B:ActualFirstHeldCountableColorPath432 Z I J Read)(z:Z):
    (add A B).at z=(A.at z).add (B.at z):=rfl

theorem add_borel (A B:ActualFirstHeldCountableColorPath432 Z I J Read)(ha:A.borel)(hb:B.borel):
    (add A B).borel:=by
  intro i j p a b
  cases p with
  | inl p=>exact ha i j p a b
  | inr p=>exact hb i j p a b

def scale (a₀:ℂ)(A:ActualFirstHeldCountableColorPath432 Z I J Read):ActualFirstHeldCountableColorPath432 Z I J Read where
  shape:=A.shape.scale a₀
  coeff z i j p:=a₀ • A.coeff z i j p

theorem scale_at (a₀:ℂ)(A:ActualFirstHeldCountableColorPath432 Z I J Read)(z:Z):
    (scale a₀ A).at z=(A.at z).scale a₀:=rfl

theorem scale_borel (a₀:ℂ)(A:ActualFirstHeldCountableColorPath432 Z I J Read)(hA:A.borel):
    (scale a₀ A).borel:=by
  intro i j p a b
  exact measurable_const.mul (hA i j p a b)

def scaleVariable (a:Z→ℂ)(z0:Z)(A:ActualFirstHeldCountableColorPath432 Z I J Read):
    ActualFirstHeldCountableColorPath432 Z I J Read where
  shape:=A.shape.scale (a z0)
  coeff z i j p:=a z • A.coeff z i j p

theorem scaleVariable_at (a:Z→ℂ)(z0:Z)(A:ActualFirstHeldCountableColorPath432 Z I J Read)(z:Z):
    (scaleVariable a z0 A).at z=(A.at z).scale (a z):=rfl

theorem scaleVariable_borel (a:Z→ℂ)(z0:Z)(A:ActualFirstHeldCountableColorPath432 Z I J Read)
    (ha:Measurable a)(hA:A.borel):(scaleVariable a z0 A).borel:=by
  intro i j p b c
  exact ha.mul (hA i j p b c)


def adj (A:ActualFirstHeldCountableColorPath432 Z I J Read):ActualFirstHeldCountableColorPath432 Z J I Read where
  shape:=A.shape.adj
  coeff z i j p:=(A.coeff z j i p)ᴴ

theorem adj_at (A:ActualFirstHeldCountableColorPath432 Z I J Read)(z:Z):
    (adj A).at z=(A.at z).adj:=rfl

theorem adj_borel (A:ActualFirstHeldCountableColorPath432 Z I J Read)(hA:A.borel):(adj A).borel:=by
  intro i j p a b
  exact continuous_star.measurable.comp (hA j i p b a)

def pow [DecidableEq I](A:ActualFirstHeldCountableColorPath432 Z I I Read):ℕ→ActualFirstHeldCountableColorPath432 Z I I Read
  | 0=>const ActualCountableColorPath.one
  | n+1=>mul A (pow A n)

theorem pow_at [DecidableEq I](A:ActualFirstHeldCountableColorPath432 Z I I Read)(z:Z)(n:ℕ):
    (pow A n).at z=(A.at z).pow n:=by induction n <;> simp [pow,ActualCountableColorPath.pow,const_at,mul_at,*]

theorem pow_borel [DecidableEq I](A:ActualFirstHeldCountableColorPath432 Z I I Read)(hA:A.borel)(n:ℕ):
    (pow A n).borel:=by
  induction n with
  | zero=>exact const_borel _
  | succ n ih=>exact mul_borel _ _ hA ih

def series (a₀:ℕ→ℂ)(A:ℕ→ActualFirstHeldCountableColorPath432 Z I J Read):
    ActualFirstHeldCountableColorPath432 Z I J Read where
  shape:=ActualCountableColorPath.series a₀ (fun k=>(A k).shape)
  coeff z i j p:=a₀ p.1 • (A p.1).coeff z i j p.2

theorem series_at (a₀:ℕ→ℂ)(A:ℕ→ActualFirstHeldCountableColorPath432 Z I J Read)(z:Z):
    (series a₀ A).at z=ActualCountableColorPath.series a₀ (fun n=>(A n).at z):=rfl

theorem series_borel (a₀:ℕ→ℂ)(A:ℕ→ActualFirstHeldCountableColorPath432 Z I J Read)
    (hA:∀n,(A n).borel):(series a₀ A).borel:=by
  intro i j p a b
  exact measurable_const.mul (hA p.1 i j p.2 a b)

def row (A:ActualFirstHeldCountableColorPath432 Z I K Read)
    (B:ActualFirstHeldCountableColorPath432 Z J K Read):ActualFirstHeldCountableColorPath432 Z (I⊕J) K Read where
  shape:=A.shape.row B.shape
  coeff z i j:=by
    cases i with
    | inl i=>exact A.coeff z i j
    | inr i=>exact B.coeff z i j

theorem row_at (A:ActualFirstHeldCountableColorPath432 Z I K Read)
    (B:ActualFirstHeldCountableColorPath432 Z J K Read)(z:Z):
    (row A B).at z=(A.at z).row (B.at z):=rfl

theorem row_borel (A:ActualFirstHeldCountableColorPath432 Z I K Read)
    (B:ActualFirstHeldCountableColorPath432 Z J K Read)(hA:A.borel)(hB:B.borel):
    (row A B).borel:=by
  intro i j
  cases i with
  | inl i=>exact hA i j
  | inr i=>exact hB i j

def col (A:ActualFirstHeldCountableColorPath432 Z I J Read)
    (B:ActualFirstHeldCountableColorPath432 Z I K Read):ActualFirstHeldCountableColorPath432 Z I (J⊕K) Read where
  shape:=A.shape.col B.shape
  coeff z i j:=by
    cases j with
    | inl j=>exact A.coeff z i j
    | inr j=>exact B.coeff z i j

theorem col_at (A:ActualFirstHeldCountableColorPath432 Z I J Read)
    (B:ActualFirstHeldCountableColorPath432 Z I K Read)(z:Z):
    (col A B).at z=(A.at z).col (B.at z):=rfl

theorem col_borel (A:ActualFirstHeldCountableColorPath432 Z I J Read)
    (B:ActualFirstHeldCountableColorPath432 Z I K Read)(hA:A.borel)(hB:B.borel):
    (col A B).borel:=by
  intro i j
  cases j with
  | inl j=>exact hA i j
  | inr j=>exact hB i j

def left (A:ActualFirstHeldCountableColorPath432 Z (I⊕J) K Read):ActualFirstHeldCountableColorPath432 Z I K Read where
  shape:=A.shape.left
  coeff z i j:=A.coeff z (.inl i) j

theorem left_at (A:ActualFirstHeldCountableColorPath432 Z (I⊕J) K Read)(z:Z):
    (left A).at z=(A.at z).left:=rfl

theorem left_borel (A:ActualFirstHeldCountableColorPath432 Z (I⊕J) K Read)(hA:A.borel):
    (left A).borel:=by intro i j; exact hA (.inl i) j

def right (A:ActualFirstHeldCountableColorPath432 Z (I⊕J) K Read):ActualFirstHeldCountableColorPath432 Z J K Read where
  shape:=A.shape.right
  coeff z i j:=A.coeff z (.inr i) j

theorem right_at (A:ActualFirstHeldCountableColorPath432 Z (I⊕J) K Read)(z:Z):
    (right A).at z=(A.at z).right:=rfl

theorem right_borel (A:ActualFirstHeldCountableColorPath432 Z (I⊕J) K Read)(hA:A.borel):
    (right A).borel:=by intro i j; exact hA (.inr i) j


def resolvedFinite (A:ActualFirstHeldCountableColorPath432 Z I J Read)
    (keep:∀i j,Finset (A.shape.Path i j)):ActualHeldPathFamily Z (I×Fin 3) (J×Fin 3) where
  shape:=actualResolvedColorFinite A.shape keep
  coeff z i j p:=A.coeff z i.1 j.1 p.val i.2 j.2

theorem resolvedFinite_at (A:ActualFirstHeldCountableColorPath432 Z I J Read)
    (keep:∀i j,Finset (A.shape.Path i j))(z:Z):
    (resolvedFinite A keep).at z=actualResolvedColorFinite (A.at z) keep:=rfl

theorem resolvedFinite_borel (A:ActualFirstHeldCountableColorPath432 Z I J Read)
    (keep:∀i j,Finset (A.shape.Path i j))(hA:A.borel):
    actualHeldPathBorel432 (resolvedFinite A keep):=by
  intro i j p
  exact hA i.1 j.1 p.val i.2 j.2

end ActualFirstHeldCountableColorPath432
end
end Step17Source.Occupied.Marked
