import ActualOccupiedPhysicalWickPrimitiveBank432
import ActualOccupiedCountableCorrectedCompression432
import ActualOldSelectedGraphScalarBasisPrice432

/-! Positive path prices of literal actual ColorPath combinators,
not a price on the canceled signed matrix. Complete 3x3 operator
norm until the final resolved endpoint. Use the actual numerical
Fourier, stationary tensor and grouped residual leaf prices.
Source-only; the grouped residual needs the original compatible
cap certificate, not the sum of two raw Gram prices. -/
namespace Step17Source.Occupied.Marked
open Matrix
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
variable {I J K Read:Type}

structure ActualColorLabelMajorantJan02 (A:ActualCountableColorPath I J Read) where
  price:∀i j,A.Path i j→ℝ
  nonneg:∀i j p,0≤price i j p
  bound:∀i j p,‖A.coeff i j p‖≤price i j p

namespace ActualColorLabelMajorantJan02
def one [DecidableEq I] :
    ActualColorLabelMajorantJan02 (ActualCountableColorPath.one (I:=I) (Read:=Read)) where
  price i j _:=if i=j then 1 else 0
  nonneg i j p:=by split <;> norm_num
  bound i j p:=by
    unfold ActualCountableColorPath.one
    split <;> simp

def zero : ActualColorLabelMajorantJan02
    (ActualCountableColorPath.zero (I:=I) (J:=J) (Read:=Read)) where
  price _ _ p:=Empty.elim p
  nonneg _ _ p:=Empty.elim p
  bound _ _ p:=Empty.elim p

def add {A B:ActualCountableColorPath I J Read}
    (p:ActualColorLabelMajorantJan02 A)(q:ActualColorLabelMajorantJan02 B):
    ActualColorLabelMajorantJan02 (A.add B) where
  price i j r:=Sum.elim (p.price i j) (q.price i j) r
  nonneg i j r:=by cases r with
    | inl a=>exact p.nonneg i j a
    | inr b=>exact q.nonneg i j b
  bound i j r:=by cases r with
    | inl a=>exact p.bound i j a
    | inr b=>exact q.bound i j b

def scale {A:ActualCountableColorPath I J Read}
    (p:ActualColorLabelMajorantJan02 A)(c:ℂ):
    ActualColorLabelMajorantJan02 (A.scale c) where
  price i j r:=‖c‖*p.price i j r
  nonneg i j r:=mul_nonneg (norm_nonneg _) (p.nonneg i j r)
  bound i j r:=by
    change ‖c • A.coeff i j r‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (p.bound i j r) (norm_nonneg _)

def mul {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    (p:ActualColorLabelMajorantJan02 A)(q:ActualColorLabelMajorantJan02 B):
    ActualColorLabelMajorantJan02 (A.mul B) where
  price i k r:=p.price i r.1 r.2.1*q.price r.1 k r.2.2
  nonneg i k r:=mul_nonneg (p.nonneg i r.1 r.2.1) (q.nonneg r.1 k r.2.2)
  bound i k r:=(norm_mul_le _ _).trans
    (mul_le_mul (p.bound i r.1 r.2.1) (q.bound r.1 k r.2.2)
      (norm_nonneg _) (p.nonneg i r.1 r.2.1))

def adj {A:ActualCountableColorPath I J Read}
    (p:ActualColorLabelMajorantJan02 A):
    ActualColorLabelMajorantJan02 A.adj where
  price i j r:=p.price j i r
  nonneg i j r:=p.nonneg j i r
  bound i j r:=by
    change ‖(A.coeff j i r)ᴴ‖ ≤ _
    -- operator adjoint is isometric
    simpa using p.bound j i r

def pow [DecidableEq I] {A:ActualCountableColorPath I I Read}
    (p:ActualColorLabelMajorantJan02 A):∀n,ActualColorLabelMajorantJan02 (A.pow n)
  | 0=>one
  | n+1=>p.mul (pow p n)

def series (c:ℕ→ℂ)(A:ℕ→ActualCountableColorPath I J Read)
    (p:∀n,ActualColorLabelMajorantJan02 (A n)):
    ActualColorLabelMajorantJan02 (ActualCountableColorPath.series c A) where
  price i j r:=‖c r.1‖*(p r.1).price i j r.2
  nonneg i j r:=mul_nonneg (norm_nonneg _) ((p r.1).nonneg i j r.2)
  bound i j r:=by
    change ‖c r.1 • (A r.1).coeff i j r.2‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((p r.1).bound i j r.2) (norm_nonneg _)

def row {A:ActualCountableColorPath I K Read}{B:ActualCountableColorPath J K Read}
    (p:ActualColorLabelMajorantJan02 A)(q:ActualColorLabelMajorantJan02 B):
    ActualColorLabelMajorantJan02 (A.row B) where
  price i k:=match i with | .inl j=>p.price j k | .inr j=>q.price j k
  nonneg i k r:=by cases i with
    | inl i=>exact p.nonneg i k r
    | inr i=>exact q.nonneg i k r
  bound i k r:=by cases i with
    | inl i=>exact p.bound i k r
    | inr i=>exact q.bound i k r

def right {A:ActualCountableColorPath (I⊕J) K Read}
    (p:ActualColorLabelMajorantJan02 A):
    ActualColorLabelMajorantJan02 A.right where
  price j k r:=p.price (.inr j) k r
  nonneg j k r:=p.nonneg (.inr j) k r
  bound j k r:=p.bound (.inr j) k r

end ActualColorLabelMajorantJan02

variable {N M:ℕ+}
variable (S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)
variable (H Cout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (KT:ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read)

def actualColorAGMajorantJan02
    (p:ActualColorLabelMajorantJan02 S)(z:ℂ):
    ActualColorLabelMajorantJan02 (actualColorAG S z) where
  price i j:=match i with
    | .inl q=>fun r=>‖Complex.exp (z/2)‖*p.price q.val j r
    | .inr q=>fun _=>if q.val=j then 1 else 0
  nonneg i j r:=by cases i with
    | inl i=>exact mul_nonneg (norm_nonneg _) (p.nonneg _ _ _)
    | inr i=>split <;> norm_num
  bound i j r:=by
    cases i with
    | inl q=>
      change ‖Complex.exp (z/2) • S.coeff q.val j r‖≤_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (p.bound _ _ _) (norm_nonneg _)
    | inr q=>simp [actualColorAG]; split <;> simp

def actualColorAFMajorantJan02
    (p:ActualColorLabelMajorantJan02 S)(z:ℂ):
    ActualColorLabelMajorantJan02 (actualColorAF S z) where
  price i j:=match i with
    | .inl q=>fun _=>if q.val=j then 1 else 0
    | .inr q=>fun r=>‖Complex.exp (z/2)‖*p.price j q.val r
  nonneg i j r:=by cases i with
    | inl i=>split <;> norm_num
    | inr i=>exact mul_nonneg (norm_nonneg _) (p.nonneg _ _ _)
  bound i j r:=by
    cases i with
    | inl q=>simp [actualColorAF]; split <;> simp
    | inr q=>
      change ‖Complex.exp (z/2) • (S.adj).coeff q.val j r‖≤_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (p.adj.bound _ _ _) (norm_nonneg _)

def actualColorStationaryCMajorantJan02
    (G P:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (g:ActualColorLabelMajorantJan02 G)(p:ActualColorLabelMajorantJan02 P):
    ActualColorLabelMajorantJan02 (actualColorStationaryC G P):=
  ((ActualColorLabelMajorantJan02.one.add (p.scale (-1))).mul g).mul p

def actualColorGramMajorantJan02
    (P B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (S_price:ActualColorLabelMajorantJan02 S)
    (p:ActualColorLabelMajorantJan02 P)(b:ActualColorLabelMajorantJan02 B)
    (h:ActualColorLabelMajorantJan02 H)(z:ℂ):
    ActualColorLabelMajorantJan02 (actualColorGram S P B H z):=
  let rf:=(actualColorAFMajorantJan02 S S_price z).mul b
  let rfsharp:=((actualColorAFMajorantJan02 S S_price (star z)).mul b).adj
  let rg:=actualColorAGMajorantJan02 S S_price z
  let rgsharp:=(actualColorAGMajorantJan02 S S_price (star z)).adj
  let hc:=ActualColorLabelMajorantJan02.one.add (h.scale (-1))
  ((rf.mul p).mul rfsharp).add ((rg.mul hc).mul rgsharp)

def actualColorKTMajorantJan02
    (P B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (S_price:ActualColorLabelMajorantJan02 S)
    (p:ActualColorLabelMajorantJan02 P)(b:ActualColorLabelMajorantJan02 B)
    (h:ActualColorLabelMajorantJan02 H)
    (Zinv:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read)
    (zi:ActualColorLabelMajorantJan02 Zinv)(z:ℂ):
    ActualColorLabelMajorantJan02 (actualColorKT S P B H Zinv z):=
  let f:=(p.mul ((actualColorAFMajorantJan02 S S_price (star z)).mul b).adj).mul zi
  let g:=((ActualColorLabelMajorantJan02.one.add (h.scale (-1))).mul
    (actualColorAGMajorantJan02 S S_price (star z)).adj).mul zi
  f.row g

/-- Exact raw graph branch types: -KT.right AG H or -Cout.
This is a literal price on the actual numbered paths, not a
price supplied for the final signed graph matrix. -/
def actualColorOutputGraphMajorantJan02
    (s:ActualColorLabelMajorantJan02 S)(h:ActualColorLabelMajorantJan02 H)
    (c:ActualColorLabelMajorantJan02 Cout)(k:ActualColorLabelMajorantJan02 KT)
    (z:ℂ):ActualColorLabelMajorantJan02 (actualColorOutputGraph S H Cout KT z):=
  (((k.right.mul (actualColorAGMajorantJan02 S s z)).mul h).scale (-1)).add (c.scale (-1))

/-- Actual corrected compression inverse: exact series label n
and its n distinct grouped residual path occurrences. -/
def actualCompressionCountableInverseMajorantJan02
    (A E:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read)
    (a:ActualColorLabelMajorantJan02 A)(e:ActualColorLabelMajorantJan02 E):
    ActualColorLabelMajorantJan02 (actualCompressionCountableInverse A E):=
  a.mul (ActualColorLabelMajorantJan02.series (fun _=>1) (fun n=>E.pow n) (fun n=>e.pow n))

/-- Literal universal grouped graph triangle bound on the exact
same raw and paired flat path. A sharper weak-profile price is
obtained by the actual connected transport/defect telescope,
not by multiplying the whole raw triangle price by g. -/
def actualColorGroupedGraphUniversalMajorantJan02
    (raw flat:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (L:ℕ)(Ustar:Paper.GaugeField M)
    (readC:(Paper.Lattice M×Fin 4)→List Read)(a:ℝ)
    (p:ActualColorLabelMajorantJan02 raw)(q:ActualColorLabelMajorantJan02 flat)
    (hU:∀i j r,‖Paper.adjoint (actualOccupiedPaperTransport Ustar i.1
      (XuGap.ActualNativeCanonicalLiftPath851.canonicalRoute
       (fun μ=>raw.lift i j r μ/(L:ℤ))))‖≤1):
    ActualColorLabelMajorantJan02 (actualColorGroupedOutputGraph raw flat shape L Ustar readC a) where
  price i j r:=p.price i j r+q.price i j (shape i j r)
  nonneg i j r:=add_nonneg (p.nonneg _ _ _) (q.nonneg _ _ _)
  bound i j r:=by
    unfold actualColorGroupedOutputGraph
    apply (norm_sub_le _ _).trans
    apply add_le_add (p.bound _ _ _)
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hU i j r)).trans (q.bound _ _ _))

end
end Step17Source.Occupied.Marked
