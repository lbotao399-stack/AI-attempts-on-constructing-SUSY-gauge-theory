import Mathlib

/-!
Exact discrete magnetic cocycle algebra. The quaternion coordinate formulas
below are the integer specialization of the already existing
lean/QuaternionSU2Haar.lean (blob 15ea46587a46ee5293272f462c3b81d1e737be6e).
They are ported here so this draft can compile within the XuGap Mathlib target,
without silently assuming the root source file is a Lake dependency.
The two generating units represent i sigma_1 and i sigma_2 (their product
represents -i sigma_3 in this quaternion convention). All lift exponents
are modulo four, since both generators square to -1.
No analytic claim about the smooth connection or its continuum/lattice gap.
-/

namespace XuGap.MagneticCocycle947

structure Quat where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def mul (p q : Quat) : Quat :=
  ⟨ p.w*q.w - p.x*q.x - p.y*q.y - p.z*q.z,
    p.w*q.x + p.x*q.w + p.y*q.z - p.z*q.y,
    p.w*q.y - p.x*q.z + p.y*q.w + p.z*q.x,
    p.w*q.z + p.x*q.y - p.y*q.x + p.z*q.w ⟩

def one : Quat := ⟨1,0,0,0⟩
def gamma1 : Quat := ⟨0,1,0,0⟩
def gamma2 : Quat := ⟨0,0,1,0⟩
def neg (p : Quat) : Quat := ⟨-p.w,-p.x,-p.y,-p.z⟩

def qpow (q : Quat) : Nat → Quat
  | 0 => one
  | n+1 => mul (qpow q n) q

/-- The constant fixed seam lift, in the ordered convention Γ2^k2 Γ1^k1. -/
def gamma (k1 k2 : Fin 4) : Quat :=
  mul (qpow gamma2 k2.val) (qpow gamma1 k1.val)

def centralSign (k1 l2 : Fin 4) (q : Quat) : Quat :=
  if (k1.val*l2.val)%2 = 0 then q else neg q

theorem gamma1_sq : mul gamma1 gamma1 = neg one := by decide
theorem gamma2_sq : mul gamma2 gamma2 = neg one := by decide
theorem gamma_anticommute : mul gamma1 gamma2 = neg (mul gamma2 gamma1) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- Exact finite verification of the constant-lift multiplier (-1)^(k1*l2).
All integer exponents reduce modulo four; the central sign is unaffected by
this reduction. Universal quantification over four Fin 4 indices is finite. -/
theorem gamma_cocycle :
    ∀ k1 k2 l1 l2 : Fin 4,
      mul (gamma k1 k2) (gamma l1 l2) =
        centralSign k1 l2 (gamma (k1+l1) (k2+l2)) := by
  decide

/-- The exponent of the magnetic transition sign is a mod-two bilinear
2-cocycle. Plane 34 carries even flux, hence contributes zero to this
exponent; the nontrivial plane is plane 12 only. -/
def parityCocycle (k l : ZMod 2 × ZMod 2) : ZMod 2 := k.1 * l.2

theorem parity_cocycle (k l m : ZMod 2 × ZMod 2) :
    parityCocycle k l + parityCocycle (k+l) m =
      parityCocycle l m + parityCocycle k (l+m) := by
  change k.1*l.2 + (k.1+l.1)*m.2 = l.1*m.2 + k.1*(l.2+m.2)
  ring

section GroupReframe

variable {G : Type*} [Group G]

/-- Once the actual smooth transition Ω(k;v) and constant lift Γ(k) have
the same central multiplier, the discrete gauge frame recursion is exactly
consistent. Here Ok is Ω(k;v+l), Ol is Ω(l;v), Okl is Ω(k+l;v).
No commutativity of the full gauge group is assumed. -/
theorem reframe_double_step
    (Gk Gl Gkl Ok Ol Okl g sign : G)
    (hG : Gk*Gl = sign*Gkl)
    (hO : Ok*Ol = sign*Okl)
    (hcentral : ∀ u : G, sign*u = u*sign) :
    Gk*(Gl*g*Ol⁻¹)*Ok⁻¹ = Gkl*g*Okl⁻¹ := by
  calc
    Gk*(Gl*g*Ol⁻¹)*Ok⁻¹ = (Gk*Gl)*g*(Ok*Ol)⁻¹ := by group
    _ = (sign*Gkl)*g*(sign*Okl)⁻¹ := by rw [hG,hO]
    _ = sign*(Gkl*g*Okl⁻¹)*sign⁻¹ := by group
    _ = (Gkl*g*Okl⁻¹)*sign*sign⁻¹ := by
      rw [hcentral (Gkl*g*Okl⁻¹)]
    _ = Gkl*g*Okl⁻¹ := by group

end GroupReframe

end XuGap.MagneticCocycle947

/- Explicit kernel dependency audit. -/
#print axioms XuGap.MagneticCocycle947.gamma1_sq
#print axioms XuGap.MagneticCocycle947.gamma2_sq
#print axioms XuGap.MagneticCocycle947.gamma_anticommute
#print axioms XuGap.MagneticCocycle947.gamma_cocycle
#print axioms XuGap.MagneticCocycle947.parity_cocycle
#print axioms XuGap.MagneticCocycle947.reframe_double_step
