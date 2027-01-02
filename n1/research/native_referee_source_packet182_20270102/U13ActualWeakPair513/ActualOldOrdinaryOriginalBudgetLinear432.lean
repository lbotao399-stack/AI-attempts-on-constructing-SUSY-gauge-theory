import ActualOldOrdinaryOriginalCompressionEnvelope432
/-! Exact fixed-stage numerical budgeting: every grouped primitive
has linear small price and bounded raw mass, so the finite original
compression tree retains a linear small parameter. Spare rate
constant is the true Stokes 4(6/a)^2, not a fitted norm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1300000
namespace ActualOldOrdinaryOriginalBudget432

def Linear (A C:ActualOldOrdinaryOriginalBudget432)(ε:ℝ≥0∞):Prop:=
  A.raw≤C.raw ∧ A.group≤C.group*ε

def mulLinear (r:ℝ≥0∞)(A B:ActualOldOrdinaryOriginalBudget432):ActualOldOrdinaryOriginalBudget432:=
  ⟨A.raw*B.raw,3*(3*(3*A.group)*(3*B.raw)+3*(3*A.raw)*(3*B.group)+r*(3*A.raw)*(3*B.raw))⟩
def adjLinear (r:ℝ≥0∞)(A:ActualOldOrdinaryOriginalBudget432):ActualOldOrdinaryOriginalBudget432:=
  ⟨A.raw,A.group+3*r*(3*A.raw)⟩
def AFLinear (r:ℝ≥0∞)(S:ActualOldOrdinaryOriginalBudget432):ActualOldOrdinaryOriginalBudget432:=
  ⟨1+ENNReal.ofReal (Real.exp (1/2))*S.raw,
    ENNReal.ofReal (Real.exp (1/2))*(S.group+3*r*(3*S.raw))+3*(3*S.raw)⟩
def AGLinear (S:ActualOldOrdinaryOriginalBudget432):ActualOldOrdinaryOriginalBudget432:=
  ⟨1+ENNReal.ofReal (Real.exp (1/2))*S.raw,ENNReal.ofReal (Real.exp (1/2))*S.group+3*(3*S.raw)⟩

theorem linearOne(ε:ℝ≥0∞):Linear one one ε:=by simp [Linear,one]
theorem Linear.add {A B C D:ActualOldOrdinaryOriginalBudget432}{ε:ℝ≥0∞}(hA:Linear A C ε)(hB:Linear B D ε):
    Linear (A.add B) (C.add D) ε:=by
  refine ⟨add_le_add hA.1 hB.1,?_⟩
  exact (add_le_add hA.2 hB.2).trans_eq (by unfold ActualOldOrdinaryOriginalBudget432.add;rw [add_mul])
theorem Linear.scale {A C:ActualOldOrdinaryOriginalBudget432}{ε:ℝ≥0∞}(z:ℂ)(h:Linear A C ε):
    Linear (scale z A) (scale z C) ε:=by
  refine ⟨mul_le_mul_left' h.1 _,?_⟩
  exact (mul_le_mul_left' h.2 _).trans_eq (by unfold ActualOldOrdinaryOriginalBudget432.scale;rw [mul_assoc])

theorem Linear.mul {A B C D:ActualOldOrdinaryOriginalBudget432}{ε r:ℝ≥0∞}{a T:ℝ}
    (hT:ENNReal.ofReal (4*T*(6/a)^2)≤r*ε)(hA:Linear A C ε)(hB:Linear B D ε):
    Linear (A.mul a T B) (mulLinear r C D) ε:=by
  refine ⟨mul_le_mul' hA.1 hB.1,?_⟩
  change 3*(3*(3*A.group)*(3*B.raw)+3*(3*A.raw)*(3*B.group)+ENNReal.ofReal (4*T*(6/a)^2)*(3*A.raw)*(3*B.raw))≤_
  calc
    _≤3*(3*(3*(C.group*ε))*(3*D.raw)+3*(3*C.raw)*(3*(D.group*ε))+(r*ε)*(3*C.raw)*(3*D.raw)):=by
      exact mul_le_mul_left' (add_le_add (add_le_add
        (mul_le_mul' (mul_le_mul_left' (mul_le_mul_left' hA.2 3) 3) (mul_le_mul_left' hB.1 3))
        (mul_le_mul' (mul_le_mul_left' (mul_le_mul_left' hA.1 3) 3) (mul_le_mul_left' hB.2 3)))
        (mul_le_mul' (mul_le_mul' hT (mul_le_mul_left' hA.1 3)) (mul_le_mul_left' hB.1 3))) 3
    _=_:=by
      unfold mulLinear
      simp only [add_mul,mul_add]
      ac_rfl

theorem Linear.adj {A C:ActualOldOrdinaryOriginalBudget432}{ε r:ℝ≥0∞}{a T:ℝ}
    (hT:ENNReal.ofReal (4*T*(6/a)^2)≤r*ε)(hA:Linear A C ε):
    Linear (A.adj a T) (adjLinear r C) ε:=by
  refine ⟨hA.1,?_⟩
  calc
    _≤C.group*ε+3*(r*ε)*(3*C.raw):=add_le_add hA.2 (mul_le_mul' (mul_le_mul_left' hT 3) (mul_le_mul_left' hA.1 3))
    _=_:=by unfold adjLinear;simp only [add_mul];ac_rfl

theorem Linear.AF {S C:ActualOldOrdinaryOriginalBudget432}{ε r:ℝ≥0∞}{a T:ℝ}{z:ℂ}
    (hT:ENNReal.ofReal (4*T*(6/a)^2)≤r*ε)(hz:ENNReal.ofReal ‖z‖≤ε)(hS:Linear S C ε):
    Linear (AF a T z S) (AFLinear r C) ε:=by
  refine ⟨add_le_add le_rfl (mul_le_mul_left' hS.1 _),?_⟩
  calc
    _≤ENNReal.ofReal (Real.exp (1/2))*(C.group*ε+3*(r*ε)*(3*C.raw))+3*ε*(3*C.raw):=
      add_le_add (mul_le_mul_left' (add_le_add hS.2 (mul_le_mul' (mul_le_mul_left' hT 3) (mul_le_mul_left' hS.1 3))) _)
        (mul_le_mul' (mul_le_mul_left' hz 3) (mul_le_mul_left' hS.1 3))
    _=_:=by unfold AFLinear;simp only [add_mul,mul_add];ac_rfl

theorem Linear.AG {S C:ActualOldOrdinaryOriginalBudget432}{ε:ℝ≥0∞}{z:ℂ}
    (hz:ENNReal.ofReal ‖z‖≤ε)(hS:Linear S C ε):
    Linear (AG z S) (AGLinear C) ε:=by
  refine ⟨add_le_add le_rfl (mul_le_mul_left' hS.1 _),?_⟩
  calc
    _≤ENNReal.ofReal (Real.exp (1/2))*(C.group*ε)+3*ε*(3*C.raw):=
      add_le_add (mul_le_mul_left' hS.2 _) (mul_le_mul' (mul_le_mul_left' hz 3) (mul_le_mul_left' hS.1 3))
    _=_:=by unfold AGLinear;simp only [add_mul];ac_rfl

def productLinear (r:ℝ≥0∞)(S P B H A:ActualOldOrdinaryOriginalBudget432)(ζ:ℂ):ActualOldOrdinaryOriginalBudget432:=
  let RF:=mulLinear r (AFLinear r S) B
  let RFsharp:=adjLinear r (mulLinear r (AFLinear r S) B)
  let RG:=AGLinear S
  let RGsharp:=adjLinear r (AGLinear S)
  let Hc:=one.add (scale (-1) H)
  let Z:=(mulLinear r (mulLinear r RF P) RFsharp).add (mulLinear r (mulLinear r RG Hc) RGsharp)
  mulLinear r (Z.add (scale (-ζ) one)) A

theorem linearProduct (a T:ℝ)(z ζ:ℂ)(ε r:ℝ≥0∞)
    (S P B H A S0 P0 B0 H0 A0:ActualOldOrdinaryOriginalBudget432)
    (hT:ENNReal.ofReal (4*T*(6/a)^2)≤r*ε)(hz:ENNReal.ofReal ‖z‖≤ε)
    (hS:Linear S S0 ε)(hP:Linear P P0 ε)(hB:Linear B B0 ε)(hH:Linear H H0 ε)(hA:Linear A A0 ε):
    Linear (product a T S P B H A z ζ) (productLinear r S0 P0 B0 H0 A0 ζ) ε:=by
  have hz':ENNReal.ofReal ‖star z‖≤ε:=by simpa using hz
  have hRF:=Linear.mul hT (Linear.AF hT hz hS) hB
  have hRFsharp:=Linear.adj hT (Linear.mul hT (Linear.AF hT hz' hS) hB)
  have hRG:=Linear.AG hz hS
  have hRGsharp:=Linear.adj hT (Linear.AG hz' hS)
  have hHc:=(linearOne ε).add (Linear.scale (-1) hH)
  have hZ:=(Linear.mul hT (Linear.mul hT hRF hP) hRFsharp).add
    (Linear.mul hT (Linear.mul hT hRG hHc) hRGsharp)
  exact Linear.mul hT (hZ.add (Linear.scale (-ζ) (linearOne ε))) hA
end ActualOldOrdinaryOriginalBudget432
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.Linear.mul
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.Linear.adj
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.Linear.AF
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.Linear.AG
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.linearProduct
