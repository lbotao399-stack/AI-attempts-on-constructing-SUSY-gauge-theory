import ActualFirstHardMidLinearGradient432
import ActualFirstStationaryUncutWilsonJet432
import ActualOrdinaryPhysicalCurlMesh432

/-! Literal first hard-two physical Fourier row on Paper.fineSite
=2*x+1. The physical phase is relative to that same odd root;
the rooted soft noise is handled in a distinct transverse pairing
receiver. No ordinary odd-box factor or independent hard noise is
inserted. Source-only candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}

def actualHardTwoFineMeshIndex432 (N:ℕ+)(m:LiftVector)(l:Fin 4→Fin 2):LiftVector:=
  fun i=>m i+(N.val:ℤ)*(l i).val

theorem actualHardTwoFineMeshMomentum432 (m:LiftVector)(l:Fin 4→Fin 2)(i:Fin 4):
    actualPhysicalMeshMomentum432 (N*2) (actualHardTwoFineMeshIndex432 N m l) i=
      (actualPhysicalMeshMomentum432 N m i+2*Real.pi*(l i).val)/2:=by
  have hN:(N.val:ℝ)≠0:=by exact_mod_cast N.pos.ne'
  unfold actualPhysicalMeshMomentum432 actualHardTwoFineMeshIndex432
  change 2*Real.pi*((m i+(N.val:ℤ)*(l i).val):ℝ)/(N.val*2:ℕ)=_
  push_cast
  field_simp [hN] <;> ring

/-- No wrap in the actual physical hard root itself; endpoint
unit step may wrap and is handled by the existing mesh wave law. -/
theorem actualHardTwoFineSiteVal432 (x:Paper.Lattice N)(i:Fin 4):
    (Paper.fineSite x i).val=2*(x i).val+1:=by
  have hx:(x i).val<N.val:=ZMod.val_lt _
  have h:(2*(x i).val+1)<(N*2:ℕ+).val:=by
    change 2*(x i).val+1<N.val*2
    omega
  unfold Paper.fineSite
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt h]

/-- Each of the 16 raw aliases gives the SAME coarse wave at
the actual odd physical root. No phase based on fictitious 2*x. -/
theorem actualHardTwoFineRootWave432 (m:LiftVector)(l:Fin 4→Fin 2)
    (x:Paper.Lattice N):
    actualPhysicalCenteredMeshWave432 (N*2) (actualHardTwoFineMeshIndex432 N m l)
      1 (Paper.fineSite x)=actualPhysicalCenteredMeshWave432 N m 0 x:=by
  unfold actualPhysicalCenteredMeshWave432
  apply Finset.prod_congr rfl
  intro i _
  rw [actualHardTwoFineSiteVal432,actualHardTwoFineMeshMomentum432]
  have hphase:Complex.I*(((actualPhysicalMeshMomentum432 N m i+
      2*Real.pi*(l i).val)/2:ℝ):ℂ)*
      (((2*(x i).val+1:ℕ):ℂ)-(1:ℤ))=
      Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)*((x i).val:ℂ)+
      (((l i).val*(x i).val:ℕ):ℂ)*(2*Real.pi*Complex.I):=by
    push_cast
    ring
  rw [hphase,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]
  simp

def actualHardTwoComplexLinearRead432 (δ:Paper.Lattice N)
    (A:actualPhysicalComplexPotential432 (N*2)):actualPhysicalComplexPotential432 N:=
  fun e=>let x:=Paper.fineSite (e.1.1+δ)
    A ((x,e.1.2),e.2)+A ((x+Paper.unitStep e.1.2,e.1.2),e.2)

theorem actualHardTwoComplexLinearRealRead432 (δ:Paper.Lattice N)
    (A:ActualPhysicalFlatPotential432 (N*2))(e:(Paper.Lattice N×Fin 4)×Fin 3):
    actualHardTwoComplexLinearRead432 δ (fun y=>(A y:ℂ)) e=
      (actualFirstHardMidLinearRead432 δ A e:ℂ):=by
  simp [actualHardTwoComplexLinearRead432,actualFirstHardMidLinearRead432]

/-- Physical two-link transfer on the actual full raw fine mode.
Keep the actual same centered MID shift delta. -/
theorem actualHardTwoComplexLinearMeshRead432 (δ:Paper.Lattice N)
    (m:LiftVector)(l:Fin 4→Fin 2)(v:Fin 4×Fin 3→ℂ)
    (e:(Paper.Lattice N×Fin 4)×Fin 3):
    let k:=actualPhysicalMeshMomentum432 (N*2) (actualHardTwoFineMeshIndex432 N m l)
    actualHardTwoComplexLinearRead432 δ
      (fun a=>actualPhysicalCenteredMeshWave432 (N*2)
        (actualHardTwoFineMeshIndex432 N m l) 1 a.1.1*v (a.1.2,a.2)) e=
      actualPhysicalCenteredMeshWave432 N m 0 (e.1.1+δ)*
        (1+Complex.exp (Complex.I*(k e.1.2:ℂ)))*v (e.1.2,e.2):=by
  dsimp [actualHardTwoComplexLinearRead432]
  rw [actualPhysicalMeshPositiveStep432,actualHardTwoFineRootWave432]
  ring

/-- The actual source hard aLin reader is exactly the same
physical complexified linear map, with its genuine center cut. -/
theorem actualFirstHardMid1_mesh432 (L:ℕ)(cutF:Paper.Lattice N)
    (A:FirstStationaryPotential (N*2))(e:(Paper.Lattice N×Fin 4)×Fin 3):
    actualHardTwoComplexLinearRead432 (actualCenteredFineShift N L cutF)
      (fun x=>(A x:ℂ)) e=(actualFirstHardMid1_432 L cutF A e:ℂ):=by
  simp [actualHardTwoComplexLinearRead432,actualFirstHardMid1_432]

/-- Actual hard line-gradient identity on the true finite alias
index. It is the physical E_l q_l=q_p used for transverse dual. -/
theorem actualHardTwoFineAliasExpDouble432 (m:LiftVector)(l:Fin 4→Fin 2)(i:Fin 4):
    let k:=actualPhysicalMeshMomentum432 (N*2) (actualHardTwoFineMeshIndex432 N m l) i
    Complex.exp (Complex.I*(k:ℂ))*Complex.exp (Complex.I*(k:ℂ))=
      Complex.exp (Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)):=by
  dsimp only
  rw [←Complex.exp_add,actualHardTwoFineMeshMomentum432]
  have he:Complex.I*(((actualPhysicalMeshMomentum432 N m i+2*Real.pi*(l i).val)/2:ℝ):ℂ)+
      Complex.I*(((actualPhysicalMeshMomentum432 N m i+2*Real.pi*(l i).val)/2:ℝ):ℂ)=
      Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)+((l i).val:ℂ)*(2*Real.pi*Complex.I):=by
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]

theorem actualHardTwoFineAliasGradient432 (m:LiftVector)(l:Fin 4→Fin 2)(i:Fin 4):
    let k:=fun j=>(actualPhysicalMeshMomentum432 (N*2) (actualHardTwoFineMeshIndex432 N m l) j:ℂ)
    (1+Complex.exp (Complex.I*k i))*histQ k i=
      histQ (fun j=>(actualPhysicalMeshMomentum432 N m j:ℂ)) i:=by
  dsimp only
  unfold histQ
  have h:=actualHardTwoFineAliasExpDouble432 (N:=N) m l i
  dsimp only at h
  calc
    _=Complex.exp (Complex.I*(actualPhysicalMeshMomentum432 (N*2)
      (actualHardTwoFineMeshIndex432 N m l) i:ℂ))*
      Complex.exp (Complex.I*(actualPhysicalMeshMomentum432 (N*2)
        (actualHardTwoFineMeshIndex432 N m l) i:ℂ))-1:=by ring
    _=_:=by rw [h]

/-- No division by p; harmonic included. A true coarse transverse
current lifts by E_l^dagger to an exactly fine-transverse current. -/
theorem actualHardTwoFineAliasTransverse432 (m:LiftVector)(l:Fin 4→Fin 2)(j:Fin 4→ℂ)
    (hj:∑ i:Fin 4,star (histQ (fun k=>(actualPhysicalMeshMomentum432 N m k:ℂ)) i)*j i=0):
    let k:=fun i=>(actualPhysicalMeshMomentum432 (N*2) (actualHardTwoFineMeshIndex432 N m l) i:ℂ)
    ∑ i:Fin 4,star (histQ k i)*(star (1+Complex.exp (Complex.I*k i))*j i)=0:=by
  dsimp only
  calc
    _=∑ i:Fin 4,star (histQ (fun k=>(actualPhysicalMeshMomentum432 N m k:ℂ)) i)*j i:=by
      apply Finset.sum_congr rfl
      intro i _
      have hi:=congrArg star (actualHardTwoFineAliasGradient432 (N:=N) m l i)
      dsimp only at hi
      rw [star_mul] at hi
      rw [←mul_assoc,hi]
    _=0:=hj

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHardTwoComplexLinearMeshRead432
#print axioms Step17Source.Occupied.Marked.actualHardTwoFineAliasTransverse432
