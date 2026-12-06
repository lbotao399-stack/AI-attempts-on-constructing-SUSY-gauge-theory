import Std

/-! Exact arithmetic for the commensurate Spin(4) comparison.
All quaternion coordinates are in the order (1,i,j,k), with real coordinate
the thermal direction. Matrix columns are images of these four basis vectors.
The principal one-step generator is A3/3. Its square on vectors is the
transpose of A/9. The finite identities, non-torsion and dyadic descent
below are formalized. -/

namespace CommensurateSpin

structure Q4 where
  t : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def add (p q : Q4) : Q4 := ⟨p.t + q.t, p.x + q.x, p.y + q.y, p.z + q.z⟩

def smul (k : Int) (p : Q4) : Q4 := ⟨k*p.t, k*p.x, k*p.y, k*p.z⟩

def conjQ (p : Q4) : Q4 := ⟨p.t, -p.x, -p.y, -p.z⟩

def mulQ (p q : Q4) : Q4 :=
  ⟨p.t*q.t - p.x*q.x - p.y*q.y - p.z*q.z,
   p.t*q.x + p.x*q.t + p.y*q.z - p.z*q.y,
   p.t*q.y - p.x*q.z + p.y*q.t + p.z*q.x,
   p.t*q.z + p.x*q.y - p.y*q.x + p.z*q.t⟩

def q1 : Q4 := ⟨1,0,0,0⟩
def qi : Q4 := ⟨0,1,0,0⟩
def qj : Q4 := ⟨0,0,1,0⟩
def qk : Q4 := ⟨0,0,0,1⟩

structure M4 where
  c0 : Q4
  c1 : Q4
  c2 : Q4
  c3 : Q4
  deriving DecidableEq, Repr

def columns (f : Q4 → Q4) : M4 := ⟨f q1, f qi, f qj, f qk⟩

def act (m : M4) (p : Q4) : Q4 :=
  add (add (smul p.t m.c0) (smul p.x m.c1)) (add (smul p.y m.c2) (smul p.z m.c3))

def prodM (m n : M4) : M4 := ⟨act m n.c0, act m n.c1, act m n.c2, act m n.c3⟩

def transposeM (m : M4) : M4 :=
  ⟨⟨m.c0.t,m.c1.t,m.c2.t,m.c3.t⟩, ⟨m.c0.x,m.c1.x,m.c2.x,m.c3.x⟩,
   ⟨m.c0.y,m.c1.y,m.c2.y,m.c3.y⟩, ⟨m.c0.z,m.c1.z,m.c2.z,m.c3.z⟩⟩

def scaleM (k : Int) (m : M4) : M4 := ⟨smul k m.c0, smul k m.c1, smul k m.c2, smul k m.c3⟩

def det3 (a b c d e f g h i : Int) : Int := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def det4 (m : M4) : Int :=
  let a := m.c0
  let b := m.c1
  let c := m.c2
  let d := m.c3
  a.t * det3 b.x c.x d.x b.y c.y d.y b.z c.z d.z -
  b.t * det3 a.x c.x d.x a.y c.y d.y a.z c.z d.z +
  c.t * det3 a.x b.x d.x a.y b.y d.y a.z b.z d.z -
  d.t * det3 a.x b.x c.x a.y b.y c.y a.z b.z c.z

/-- Numerators of u and v with denominator 3, and of the spatial half-turn
with denominator √2. The generator acts on a vector by u p conj(v). -/
def unum : Q4 := ⟨1,2,2,0⟩
def vnum : Q4 := ⟨1,2,-2,0⟩
def hnum : Q4 := ⟨0,1,1,0⟩

def A : M4 := ⟨⟨1,0,4,8⟩, ⟨0,9,0,0⟩, ⟨-4,0,-7,4⟩, ⟨8,0,-4,1⟩⟩
def H : M4 := ⟨q1, qj, qi, ⟨0,0,0,-1⟩⟩

theorem spinNumerators :
    mulQ unum (conjQ unum) = smul 9 q1 ∧
    mulQ vnum (conjQ vnum) = smul 9 q1 ∧
    mulQ hnum (conjQ hnum) = smul 2 q1 ∧
    columns (fun p => mulQ (mulQ unum p) (conjQ vnum)) = A ∧
    columns (fun p => mulQ (mulQ hnum p) (conjQ hnum)) = scaleM 2 H := by decide

theorem properIsometry :
    prodM (transposeM A) A = scaleM 81 (columns id) ∧ det4 A = (9:Int)^4 ∧
    prodM (transposeM H) H = columns id ∧ det4 H = 1 := by decide

theorem apCommonCover (n : Q4) :
    (act (transposeM A) n).t % 2 = (9 * n.t) % 2 := by
  cases n
  simp [act, add, smul, A, transposeM]
  omega

theorem forwardTemporalParity (n : Q4) : (act A n).t % 2 = n.t % 2 := by
  cases n
  simp [act, add, smul, A]
  omega

theorem liftConjugations :
    mulQ hnum unum = mulQ unum hnum ∧
    mulQ hnum vnum = mulQ (conjQ vnum) hnum := by decide

/-- The two products have common denominator 81. On the right each pure
factor has denominator 9, accounting for the explicit multiplier 9. -/
theorem separateSpinFactors :
    prodM A (prodM H (prodM A H)) =
      scaleM 9 (columns (fun p => mulQ (mulQ unum unum) p)) ∧
    prodM A (prodM H (prodM (transposeM A) H)) =
      scaleM 9 (columns (fun p => mulQ p (conjQ (mulQ vnum vnum)))) := by decide

def taxi (n : Q4) : Nat := n.t.natAbs + n.x.natAbs + n.y.natAbs + n.z.natAbs

theorem separatedDisplacements :
    act A qj = ⟨-4,0,-7,4⟩ ∧ taxi (smul 9 qj) = 9 ∧ taxi (act A qj) = 15 := by decide

/-! A one-step projected generator uses unit spinors with denominator √3.
Its square differs from the inverse of the denominator-9 lift by the
central element (-1,-1), which acts identically on vectors. -/

def u3num : Q4 := ⟨1,1,1,0⟩
def v3num : Q4 := ⟨1,1,-1,0⟩
def A3 : M4 := ⟨⟨1,0,2,2⟩, ⟨0,3,0,0⟩, ⟨-2,0,-1,2⟩, ⟨2,0,-2,1⟩⟩

theorem oneStepLift :
    mulQ u3num (conjQ u3num) = smul 3 q1 ∧
    mulQ v3num (conjQ v3num) = smul 3 q1 ∧
    columns (fun p => mulQ (mulQ u3num p) (conjQ v3num)) = A3 ∧
    prodM (transposeM A3) A3 = scaleM 9 (columns id) ∧ det4 A3 = (3:Int)^4 := by decide

theorem oneStepSpinSquare :
    mulQ u3num u3num = smul (-1) (conjQ unum) ∧
    mulQ v3num v3num = smul (-1) (conjQ vnum) ∧
    prodM A3 A3 = transposeM A := by decide

theorem oneStepSeparation :
    mulQ hnum u3num = mulQ u3num hnum ∧
    mulQ hnum v3num = mulQ (conjQ v3num) hnum ∧
    prodM A3 (prodM H (prodM A3 H)) =
      scaleM 3 (columns (fun p => mulQ (mulQ u3num u3num) p)) ∧
    prodM A3 (prodM H (prodM (transposeM A3) H)) =
      scaleM 3 (columns (fun p => mulQ p (conjQ (mulQ v3num v3num)))) := by decide

theorem oneStepAP (n : Q4) : (act (transposeM A3) n).t % 2 = (3 * n.t) % 2 := by
  cases n
  simp [act, add, smul, A3, transposeM]
  omega

def divisibleByThree (n : Q4) : Prop :=
  n.t%3=0 ∧ n.x%3=0 ∧ n.y%3=0 ∧ n.z%3=0

/-- An integer site in source coordinates has integer rotated image. -/
theorem sourceCoincidence (n : Q4) :
    divisibleByThree (act A3 n) ↔ (n.t-2*n.y+2*n.z)%3=0 := by
  cases n
  simp [divisibleByThree, act, add, smul, A3]
  omega

/-- An integer ambient site also lies on the rotated integer lattice. -/
theorem targetCoincidence (n : Q4) :
    divisibleByThree (act (transposeM A3) n) ↔ (n.t+2*n.y+2*n.z)%3=0 := by
  cases n
  simp [divisibleByThree, act, add, smul, A3, transposeM]
  omega

theorem oneStepDistance :
    act A3 qj = ⟨-2,0,-1,2⟩ ∧ taxi (smul 3 qj) = 3 ∧ taxi (act A3 qj) = 5 := by decide

/-! Powers of each numerator stay in the copy of the complex plane
generated by i+j or i-j. In either plane the generator of the imaginary
direction has square -2. The imaginary coefficient never vanishes modulo 3
at a positive exponent. This gives non-torsion of the normalized lifts. -/

def qpow (p : Q4) : Nat → Q4
  | 0 => q1
  | n+1 => mulQ (qpow p n) p

def powerCoefficients : Nat → Int × Int
  | 0 => (1,0)
  | n+1 =>
    let (a,b) := powerCoefficients n
    (a-4*b, 2*a+b)

theorem quaternionPowers (n : Nat) :
    qpow unum n = ⟨(powerCoefficients n).1,(powerCoefficients n).2,
                    (powerCoefficients n).2,0⟩ ∧
    qpow vnum n = ⟨(powerCoefficients n).1,(powerCoefficients n).2,
                    -(powerCoefficients n).2,0⟩ := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [qpow, qpow, ih.1, ih.2]
    cases he : powerCoefficients n with
    | mk a b =>
      simp [powerCoefficients, he, mulQ, unum, vnum]
      omega

private theorem powerCycle (n : Nat) :
    ((powerCoefficients (n+1)).1 % 3 = 1 ∧ (powerCoefficients (n+1)).2 % 3 = 2) ∨
    ((powerCoefficients (n+1)).1 % 3 = 2 ∧ (powerCoefficients (n+1)).2 % 3 = 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases he : powerCoefficients (n+1) with
    | mk a b =>
      rw [he] at ih
      change (a%3=1 ∧ b%3=2) ∨ (a%3=2 ∧ b%3=1) at ih
      rw [powerCoefficients, he]
      change ((a-4*b)%3=1 ∧ (2*a+b)%3=2) ∨ ((a-4*b)%3=2 ∧ (2*a+b)%3=1)
      omega

theorem nonScalarPositivePowers (n : Nat) :
    (qpow unum (n+1)).x ≠ 0 ∧ (qpow vnum (n+1)).x ≠ 0 := by
  rw [(quaternionPowers (n+1)).1, (quaternionPowers (n+1)).2]
  have h := powerCycle n
  simp
  omega

/-- Signed rational numerators of the pure factors extracted from the
one-step generator. Both have real coordinate -1 and denominator 3. -/
def stepCoefficients : Nat → Int × Int
  | 0 => (1,0)
  | n+1 =>
    let (a,b) := stepCoefficients n
    (-a-4*b, 2*a-b)

theorem oneStepPurePowers (n : Nat) :
    qpow (mulQ u3num u3num) n = ⟨(stepCoefficients n).1,(stepCoefficients n).2,
                                 (stepCoefficients n).2,0⟩ ∧
    qpow (mulQ v3num v3num) n = ⟨(stepCoefficients n).1,(stepCoefficients n).2,
                                 -(stepCoefficients n).2,0⟩ := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [qpow, qpow, ih.1, ih.2]
    cases he : stepCoefficients n with
    | mk a b =>
      simp [stepCoefficients, he, mulQ, u3num, v3num]
      omega

theorem oneStepPureResidue (n : Nat) :
    (stepCoefficients (n+1)).1 % 3 = 2 ∧ (stepCoefficients (n+1)).2 % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases he : stepCoefficients (n+1) with
    | mk a b =>
      rw [he] at ih
      change a%3=2 ∧ b%3=2 at ih
      rw [stepCoefficients, he]
      change (-a-4*b)%3=2 ∧ (2*a-b)%3=2
      omega

theorem oneStepNonScalar (n : Nat) :
    (qpow (mulQ u3num u3num) (n+1)).x ≠ 0 ∧
    (qpow (mulQ v3num v3num) (n+1)).x ≠ 0 := by
  rw [(oneStepPurePowers (n+1)).1, (oneStepPurePowers (n+1)).2]
  have h := oneStepPureResidue n
  simp
  omega

theorem transverseAxes :
    let b : Q4 := ⟨0,1,1,0⟩
    let c : Q4 := ⟨0,1,-1,0⟩
    mulQ (mulQ qi b) (conjQ qi) = c ∧
    add (mulQ b c) (smul (-1) (mulQ c b)) = smul (-4) qk := by decide

/-! A primitive integral column with squared norm 4^k must have k ≤ 1. -/

private theorem squareResidue (a : Int) :
    (a*a%8=0 ∧ a%2=0) ∨ (a*a%8=4 ∧ a%2=0) ∨ (a*a%8=1 ∧ a%2=1) := by
  have h := Int.mul_emod a a 8
  have ha : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
            a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha <;> rw [ha] at h <;> omega

theorem fourSquareEven (a b c d : Int) (hz : (a*a+b*b+c*c+d*d)%8 = 0) :
    a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0 := by
  have ha := squareResidue a
  have hb := squareResidue b
  have hc := squareResidue c
  have hd := squareResidue d
  omega

theorem primitiveDyadicExponent (a b c d : Int) (k : Nat)
    (hn : a*a+b*b+c*c+d*d = (4:Int)^k)
    (hp : ¬ (a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0)) : k ≤ 1 := by
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      have hz : (a*a+b*b+c*c+d*d)%8 = 0 := by
        rw [hn, Int.pow_succ, Int.pow_succ]
        omega
      exact False.elim (hp (fourSquareEven _ _ _ _ hz))

#print axioms spinNumerators
#print axioms properIsometry
#print axioms apCommonCover
#print axioms forwardTemporalParity
#print axioms liftConjugations
#print axioms separateSpinFactors
#print axioms separatedDisplacements
#print axioms oneStepLift
#print axioms oneStepSpinSquare
#print axioms oneStepSeparation
#print axioms oneStepAP
#print axioms sourceCoincidence
#print axioms targetCoincidence
#print axioms oneStepDistance
#print axioms quaternionPowers
#print axioms nonScalarPositivePowers
#print axioms oneStepPurePowers
#print axioms oneStepPureResidue
#print axioms oneStepNonScalar
#print axioms transverseAxes
#print axioms fourSquareEven
#print axioms primitiveDyadicExponent

end CommensurateSpin
