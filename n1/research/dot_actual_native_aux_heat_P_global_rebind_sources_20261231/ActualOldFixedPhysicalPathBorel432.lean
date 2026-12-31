import ActualOldHistorySameXCompression432
import ActualOldHistoryPhysicalPrimitiveMeasurable432

/-! Exact fixed-label Borel certificate for the literal actual
countable physical path expression operations. Every certificate
has the SAME numbered path type at each chart; coefficients,
lift/read/weight evaluated by existing actual donor. No signed
tsum or numerical-zero deletion. Powers and series use true
dependent exponents; a finite selected path is one finite product. -/
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]
variable {I J K Read:Type*}

structure ActualOldFixedPathBorel432 (Z I J Read:Type*) [MeasurableSpace Z] where
  Path:I→J→Type
  coeff:Z→∀i j,Path i j→ActualColorBlock
  lift:∀i j,Path i j→XuGap.ActualNativeCanonicalLiftPath851.LiftVector
  reads:Z→∀i j,Path i j→List Read
  weight:Z→∀i j,Path i j→ℝ
  weight_nonneg:∀z i j p,0≤weight z i j p
  measurableCoeff:∀i j p a b,Measurable (fun z=>coeff z i j p a b)

namespace ActualOldFixedPathBorel432

def bank(A:ActualOldFixedPathBorel432 Z I J Read)(z:Z):ActualCountableColorPath I J Read:=
  ⟨A.Path,A.coeff z,A.lift,A.reads z,A.weight z,A.weight_nonneg z⟩

def constant(A:ActualCountableColorPath I J Read):ActualOldFixedPathBorel432 Z I J Read where
  Path:=A.Path
  coeff _:=A.coeff
  lift:=A.lift
  reads _:=A.reads
  weight _:=A.weight
  weight_nonneg _:=A.weight_nonneg
  measurableCoeff _ _ _ _ _:=measurable_const

def add(A B:ActualOldFixedPathBorel432 Z I J Read):ActualOldFixedPathBorel432 Z I J Read where
  Path i j:=A.Path i j⊕B.Path i j
  coeff z i j p:=(A.bank z).add (B.bank z) |>.coeff i j p
  lift i j p:=Sum.elim (A.lift i j) (B.lift i j) p
  reads z i j p:=(A.bank z).add (B.bank z) |>.reads i j p
  weight z i j p:=(A.bank z).add (B.bank z) |>.weight i j p
  weight_nonneg z i j p:=((A.bank z).add (B.bank z)).weight_nonneg i j p
  measurableCoeff i j p a b:=by
    cases p with
    | inl q=>exact A.measurableCoeff i j q a b
    | inr q=>exact B.measurableCoeff i j q a b

def scale(c:Z→ℂ)(hc:Measurable c)(A:ActualOldFixedPathBorel432 Z I J Read):
    ActualOldFixedPathBorel432 Z I J Read where
  Path:=A.Path
  coeff z:=(A.bank z |>.scale (c z)).coeff
  lift:=A.lift
  reads:=A.reads
  weight:=A.weight
  weight_nonneg:=A.weight_nonneg
  measurableCoeff i j p a b:=by
    simp only [bank,ActualCountableColorPath.scale,Matrix.smul_apply,smul_eq_mul]
    exact hc.mul (A.measurableCoeff i j p a b)

def adj(A:ActualOldFixedPathBorel432 Z I J Read):ActualOldFixedPathBorel432 Z J I Read where
  Path i j:=A.Path j i
  coeff z:=(A.bank z).adj.coeff
  lift i j p:=-(A.lift j i p)
  reads z:=(A.bank z).adj.reads
  weight z:=(A.bank z).adj.weight
  weight_nonneg z:=(A.bank z).adj.weight_nonneg
  measurableCoeff i j p a b:=by
    exact (A.measurableCoeff j i p b a).star

def mul(A:ActualOldFixedPathBorel432 Z I J Read)(B:ActualOldFixedPathBorel432 Z J K Read):
    ActualOldFixedPathBorel432 Z I K Read where
  Path i k:=Σ j:J,A.Path i j×B.Path j k
  coeff z:=(A.bank z |>.mul (B.bank z)).coeff
  lift i k p:=A.lift i p.1 p.2.1+B.lift p.1 k p.2.2
  reads z:=(A.bank z |>.mul (B.bank z)).reads
  weight z:=(A.bank z |>.mul (B.bank z)).weight
  weight_nonneg z:=(A.bank z |>.mul (B.bank z)).weight_nonneg
  measurableCoeff i k p a b:=by
    unfold ActualCountableColorPath.mul bank
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ (fun c _=>
      (A.measurableCoeff i p.1 p.2.1 a c).mul (B.measurableCoeff p.1 k p.2.2 c b))

def pow[DecidableEq I](A:ActualOldFixedPathBorel432 Z I I Read):
    ℕ→ActualOldFixedPathBorel432 Z I I Read
  | 0=>constant ActualCountableColorPath.one
  | n+1=>A.mul (pow A n)

theorem pow_bank[DecidableEq I](A:ActualOldFixedPathBorel432 Z I I Read)(z:Z)(n:ℕ):
    (pow A n).bank z=ActualCountableColorPath.pow (A.bank z) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [pow,ActualCountableColorPath.pow,bank,mul,ih]

def series(c:ℕ→Z→ℂ)(hc:∀n,Measurable (c n))(A:ℕ→ActualOldFixedPathBorel432 Z I J Read):
    ActualOldFixedPathBorel432 Z I J Read where
  Path i j:=Σ n:ℕ,(A n).Path i j
  coeff z i j p:=c p.1 z • (A p.1).coeff z i j p.2
  lift i j p:=(A p.1).lift i j p.2
  reads z i j p:=(A p.1).reads z i j p.2
  weight z i j p:=(A p.1).weight z i j p.2
  weight_nonneg z i j p:=(A p.1).weight_nonneg z i j p.2
  measurableCoeff i j p a b:=by
    simp only [Matrix.smul_apply,smul_eq_mul]
    exact (hc p.1).mul ((A p.1).measurableCoeff i j p.2 a b)

@[simp] theorem add_bank(A B:ActualOldFixedPathBorel432 Z I J Read)(z:Z):
    (A.add B).bank z=(A.bank z).add (B.bank z):=rfl
@[simp] theorem scale_bank(c:Z→ℂ)(hc:Measurable c)(A:ActualOldFixedPathBorel432 Z I J Read)(z:Z):
    (scale c hc A).bank z=(A.bank z).scale (c z):=rfl
@[simp] theorem adj_bank(A:ActualOldFixedPathBorel432 Z I J Read)(z:Z):
    A.adj.bank z=(A.bank z).adj:=rfl
@[simp] theorem mul_bank(A:ActualOldFixedPathBorel432 Z I J Read)(B:ActualOldFixedPathBorel432 Z J K Read)(z:Z):
    (A.mul B).bank z=(A.bank z).mul (B.bank z):=rfl
@[simp] theorem const_bank(A:ActualCountableColorPath I J Read)(z:Z):
    (constant (Z:=Z) A).bank z=A:=rfl
@[simp] theorem series_bank(c:ℕ→Z→ℂ)(hc:∀n,Measurable (c n))
    (A:ℕ→ActualOldFixedPathBorel432 Z I J Read)(z:Z):
    (series c hc A).bank z=ActualCountableColorPath.series (fun n=>c n z) (fun n=>(A n).bank z):=rfl

end ActualOldFixedPathBorel432
end
end Step17Source.Occupied.Marked
