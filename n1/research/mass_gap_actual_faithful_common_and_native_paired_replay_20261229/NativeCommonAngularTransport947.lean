import XuGap.DirectionalMatch
import XuGap.DottedSpin

noncomputable section
namespace XuGap
open Filter
variable {V W I A Z : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]

/-- The index and scalar tests are the original common Euclidean probes.
Only their point labels are transported by the faithful equivalence. -/
def Separated.onFaithful (P : Separated I W) (e : V ≃ₗ[ℂ] W) : Separated I V where
  eval i := (P.eval i).comp e.toLinearMap
  detects h := e.injective (P.detects h)

@[simp] theorem Separated.onFaithful_eval (P : Separated I W) (e : V ≃ₗ[ℂ] W)
    (i : I) (v : V) : (P.onFaithful e).eval i v = P.eval i (e v) := rfl

def AngularWord.onFaithful {P : Separated I W}
    (U : AngularWord P A) (e : V ≃ₗ[ℂ] W) : AngularWord (P.onFaithful e) A where
  n := U.n
  c := U.c
  field a k := e.symm (U.field a k)
  test := U.test
  rem a i := by simpa using U.rem a i

@[simp] theorem AngularWord.onFaithful_part {P : Separated I W}
    (U : AngularWord P A) (e : V ≃ₗ[ℂ] W) (F : FinitePart) (a : A) :
    e ((U.onFaithful e).part F a) = U.part F a := by
  simp [AngularWord.part,AngularWord.onFaithful]

@[simp] theorem AngularWord.onFaithful_localSum {P : Separated I W}
    (U : AngularWord P A) (e : V ≃ₗ[ℂ] W) (a : A) (t : ℝ) :
    e ((U.onFaithful e).localSum a t) = U.localSum a t := by
  simp [AngularWord.localSum,AngularWord.onFaithful]

def commonPullEnd (e : V ≃ₗ[ℂ] W) (f : Module.End ℂ W) : Module.End ℂ V :=
  e.symm.toLinearMap.comp (f.comp e.toLinearMap)

@[simp] theorem commonPullEnd_read (e : V ≃ₗ[ℂ] W) (f : Module.End ℂ W) (v : V) :
    e (commonPullEnd e f v) = f (e v) := by
  simp [commonPullEnd]

/-- Transport a linear spin column in both the field and spinor inputs;
the spinor itself and its actual complex-linear polarization do not change. -/
def commonPullColumn (e : V ≃ₗ[ℂ] W) (f : W →ₗ[ℂ] Z →ₗ[ℂ] W) :
    V →ₗ[ℂ] Z →ₗ[ℂ] V where
  toFun v := e.symm.toLinearMap.comp (f (e v))
  map_add' u v := by ext z; simp
  map_smul' c v := by ext z; simp

@[simp] theorem commonPullColumn_read (e : V ≃ₗ[ℂ] W)
    (f : W →ₗ[ℂ] Z →ₗ[ℂ] W) (v : V) (z : Z) :
    e (commonPullColumn e f v z) = f (e v) z := by
  simp [commonPullColumn]

def DottedSpin.onFaithful (D : DottedSpin W Z) (e : V ≃ₗ[ℂ] W) :
    DottedSpin V Z where
  q := commonPullEnd e D.q
  source := commonPullEnd e D.source
  target := commonPullEnd e D.target
  proj v := by
    apply e.injective
    simpa using D.proj (e v)
  casimir := commonPullEnd e D.casimir
  first := commonPullEnd e D.first
  fundamental := commonPullColumn e D.fundamental
  component k := commonPullEnd e (D.component k)
  finite v := by
    obtain ⟨s,h⟩ := D.finite (e v)
    refine ⟨s,e.injective ?_⟩
    simpa only [commonPullEnd_read,map_add,map_sum] using h
  small v := by
    apply e.injective
    simpa only [commonPullEnd_read,map_smul] using D.small (e v)
  large k v := by
    apply e.injective
    simpa only [commonPullEnd_read,map_smul] using D.large k (e v)

def DottedFrame.onFaithful {D : DottedSpin W Z} {z : Z} {q : Module.End ℂ W}
    (G : DottedFrame D z q) (e : V ≃ₗ[ℂ] W) :
    DottedFrame (D.onFaithful e) z (commonPullEnd e q) where
  act := commonPullEnd e G.act
  rotate v := by
    apply e.injective
    simpa [DottedSpin.onFaithful] using G.rotate (e v)
  commute v := by
    apply e.injective
    simpa [DottedSpin.onFaithful] using G.commute (e v)
  column v := by
    apply e.injective
    simpa [DottedSpin.onFaithful] using G.column (e v)

#print axioms XuGap.Separated.onFaithful_eval
#print axioms XuGap.AngularWord.onFaithful_part
#print axioms XuGap.AngularWord.onFaithful_localSum
#print axioms XuGap.commonPullEnd_read
#print axioms XuGap.commonPullColumn_read
#print axioms XuGap.DottedSpin.onFaithful
#print axioms XuGap.DottedFrame.onFaithful
end XuGap
