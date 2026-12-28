import Mathlib
namespace XuGap.NativeMagneticAdmissibleLift947
noncomputable section

variable {V G:Type*} [AddCommGroup V] [Group G]
variable {X:Type*}

def reframe (Gamma:V→G) (Omega:V→X→G) (base:X→G) (x:X) (k:V):G :=
  Gamma k*base x*(Omega k x)⁻¹

/-- Explicit integer-cover frame; the fixed native boundary gamma
and smooth magnetic transition share the same CENTRAL multiplier.
The frame is defined independently at each representative vertex,
without invoking a smooth trivialization of the original P bundle. -/
theorem reframe_shift
    (shift:V→X→X) (Gamma:V→G) (Omega:V→X→G) (sign:V→V→G) (base:X→G)
    (hG:∀ l k,Gamma l*Gamma k=sign l k*Gamma (l+k))
    (hO:∀ l k x,Omega l (shift k x)*Omega k x=sign l k*Omega (l+k) x)
    (hcentral:∀ l k g,sign l k*g=g*sign l k)
    (x:X) (l k:V):
    reframe Gamma Omega base x (l+k)=
      Gamma l*reframe Gamma Omega base x k*(Omega l (shift k x))⁻¹ := by
  symm
  unfold reframe
  calc
    _=(Gamma l*Gamma k)*base x*(Omega l (shift k x)*Omega k x)⁻¹:=by group
    _=(sign l k*Gamma (l+k))*base x*(sign l k*Omega (l+k) x)⁻¹:=by rw [hG,hO]
    _=sign l k*(Gamma (l+k)*base x*(Omega (l+k) x)⁻¹)*(sign l k)⁻¹:=by group
    _= (Gamma (l+k)*base x*(Omega (l+k) x)⁻¹)*sign l k*(sign l k)⁻¹:=by rw [hcentral]
    _= _:=by group

def framedLink (g:G) (u:G) (h:G):G:=h*u*g⁻¹

/-- Exact finite native link with original fixed P boundary twist.
The smooth sampled link and its endpoint frames may be arbitrary
actual representatives obeying their given transition law. -/
theorem framedLink_shift
    (Gamma Omx Omy gx gy u:G):
    framedLink (Gamma*gx*Omx⁻¹) (Omy*u*Omx⁻¹) (Gamma*gy*Omy⁻¹)=
      Gamma*framedLink gx u gy*Gamma⁻¹ := by
  unfold framedLink
  group

theorem native_reframed_link_shift
    (shift:V→X→X) (Gamma:V→G) (Omega:V→X→G) (sign:V→V→G) (base:X→G)
    (hG:∀ l k,Gamma l*Gamma k=sign l k*Gamma (l+k))
    (hO:∀ l k x,Omega l (shift k x)*Omega k x=sign l k*Omega (l+k) x)
    (hcentral:∀ l k g,sign l k*g=g*sign l k)
    (x y:X) (kx ky l:V) (u:G) :
    let shiftedU := Omega l (shift ky y)*u*(Omega l (shift kx x))⁻¹
    framedLink (reframe Gamma Omega base x (l+kx)) shiftedU (reframe Gamma Omega base y (l+ky)) =
       Gamma l*framedLink (reframe Gamma Omega base x kx) u (reframe Gamma Omega base y ky)* (Gamma l)⁻¹ := by
  rw [reframe_shift shift Gamma Omega sign base hG hO hcentral,
    reframe_shift shift Gamma Omega sign base hG hO hcentral]
  exact framedLink_shift _ _ _ _ _ _

/-- Holonomy of an actual closed elementary path changes by one
root conjugation. No plaquette chord changes under the frame. -/
theorem framedPlaquette (g0 g1 g2 g3 u0 u1 u2 u3:G) :
    framedLink g3 u3 g0 * framedLink g2 u2 g3 * framedLink g1 u1 g2 * framedLink g0 u0 g1=
      g0*(u3*u2*u1*u0)*g0⁻¹ := by
  unfold framedLink
  group

end
end XuGap.NativeMagneticAdmissibleLift947
#print axioms XuGap.NativeMagneticAdmissibleLift947.reframe_shift
#print axioms XuGap.NativeMagneticAdmissibleLift947.framedLink_shift
#print axioms XuGap.NativeMagneticAdmissibleLift947.native_reframed_link_shift
#print axioms XuGap.NativeMagneticAdmissibleLift947.framedPlaquette
