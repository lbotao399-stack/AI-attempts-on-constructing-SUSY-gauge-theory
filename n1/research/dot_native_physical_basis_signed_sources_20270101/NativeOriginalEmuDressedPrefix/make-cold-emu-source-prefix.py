from pathlib import Path
import hashlib
p=Path(__file__).resolve().parent
sources={
'Fill':('YM/CF/Emu/Fill.lean','e77446fc3ca7b46cff524142e4c4a66b79586ad8f72520312ee763a372878ba9'),
'Town':('YM/CF/Emu/Town.lean','b448ed64c62d9b19595f6a1c41503979f997fdf218d1849a88a1ce27cb6476c0'),
'Fez':('YM/CF/Emu/Fez.lean','f656ce741a98f93d26bbdd5775a15537ce5507e9d8c66be204727b46bf5ad21d'),
'Fame':('YM/CF/Emu/Fame.lean','8f70d7ca1889591361238338a23dff305cefe3f8bd8b1988593b8b763ad02440'),
'Law':('YM/CF/Emu/Law.lean','860dd6995da2ddbf91e26ead8a239662ef02a5c4242f296d6c46c376c223a8ea'),
'Wits':('YM/CF/Flare/Wits.lean','82581c4b63b99430a6351aad2dd5601a0914d4aa4ccd38131aa8fb50e5bd124d'),
}
def cut(n,a,b):
 f,h=sources[n]
 data=(p/'project'/f).read_bytes()
 assert hashlib.sha256(data).hexdigest()==h,(n,'source hash mismatch')
 return f'\n/- Exact source-body slice {f}:{a}-{b}, SHA256 {h}. -/\n'+''.join(data.decode().splitlines(True)[a-1:b])
out='''import ActualPortEmuDressedSourceLight432
import YM.CF.Sedge.Plume

/-! Exact original-name source declaration prefix, not a full import of
Emu.Fill, Town, Fame, Law, Fez or Flare.Wits. Each extracted declaration
body is SHA-pinned, with the actual native physical imports. Full-module
coimport remains a separate proof-build obligation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace YM.CF.Flare
open YM YM.CF YM.CF.Fock
variable {n:Type*}[LinearOrder n][Fintype n]
'''
out+=cut('Wits',18,19)+'\nend YM.CF.Flare\n'
out+='''namespace YM.CF.Emu
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Flare Matrix Finset
open scoped Matrix Kronecker InnerProductSpace Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {N:Side}
'''
out+=cut('Fill',10,19)+cut('Fill',25,29)+cut('Fill',39,47)
out+='\nsection\nvariable {n:Type*}[LinearOrder n][Fintype n]\n'+cut('Fez',24,24)+'\nend\n'
out+=cut('Town',11,15)+'\nsection\nvariable {α n:Type*}[LinearOrder n][Fintype n]\n'+cut('Fame',42,42)+'\nend\n'
out+='\nvariable {α:Type*}\n'+cut('Law',14,16)+'\nend YM.CF.Emu\n'
out+='''\n#print axioms YM.CF.Emu.tint
#print axioms YM.CF.Emu.wing_m
#print axioms YM.CF.Emu.hinge
#print axioms YM.CF.Emu.nac_k
'''
(p/'ActualPortEmuOriginalPrefix432.lean').write_text(out)
