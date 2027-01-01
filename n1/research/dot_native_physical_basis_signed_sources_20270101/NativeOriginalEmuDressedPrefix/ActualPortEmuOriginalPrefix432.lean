import ActualPortEmuDressedSourceLight432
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

/- Exact source-body slice YM/CF/Flare/Wits.lean:18-19, SHA256 82581c4b63b99430a6351aad2dd5601a0914d4aa4ccd38131aa8fb50e5bd124d. -/
abbrev Reader0(n:Type*)[LinearOrder n][Fintype n]:= Bool × Ket n
def ton(v:Reader0 n):= creed v.1 v.2

end YM.CF.Flare
namespace YM.CF.Emu
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Flare Matrix Finset
open scoped Matrix Kronecker InnerProductSpace Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {N:Side}

/- Exact source-body slice YM/CF/Emu/Fill.lean:10-19, SHA256 e77446fc3ca7b46cff524142e4c4a66b79586ad8f72520312ee763a372878ba9. -/
-- generated legs. path order may vary arbitrarily. common base o.
structure Wing where
 a : SpinIdx
 x : Slot
 ord : Lattice.Order
def hub(a: Wing)(o:Site N)(z:Cover): Single N:=((o+wrap N z,a.a),a.x)
def stemF(o:Site N)(z:Cover)(a:Wing)(U:Bkg (More N))(h:E): E := (travel U (node o) (leap z a.ord))⁻¹*h
-- embed
abbrev cote(K:UNI Slot):UNI (Single N):=⟨jump (Equiv.refl _) (fun _=>K.val),jump_unitary _ _ (fun _=>K.property)⟩
def hint(o:Site N)(z:Cover)(a:Wing)(U:Bkg (More N))(h:E):Ket (Single N) := wind o z • acts (cote (matter (stemF o z a U h))).val (basisKet (hub a o z))

/- Exact source-body slice YM/CF/Emu/Fill.lean:25-29, SHA256 e77446fc3ca7b46cff524142e4c4a66b79586ad8f72520312ee763a372878ba9. -/
lemma tint(o:Site N)(z:Cover)(a:Wing)(k:E): acts (cote (matter k)).val (basisKet (hub a o z))=∑ i:Slot,(matter k).val i a.x • basisKet ((hub a o z).1,i):=by
 let A:=hub a o z; apply PiLp.ext; intro j; rw [basis_act]; simp only [WithLp.ofLp_sum,Finset.sum_apply,basis_apply,ite_true,WithLp.ofLp_smul,Pi.smul_apply, smul_eq_mul, mul_ite,mul_one,mul_zero]; rcases j with ⟨j,i⟩; -- tune
 rw [sum_eq_single i]; swap; · intro m _ e; rw [if_neg (fun w=>e (Prod.mk.inj w).2.symm)]
 swap; · simp
 change jump _ _ _ _=_; rw [jump_apply]; simp only [Equiv.refl_apply,Prod.mk.injEq, and_self,and_true,eq_self]; rfl -- inspect

/- Exact source-body slice YM/CF/Emu/Fill.lean:39-47, SHA256 e77446fc3ca7b46cff524142e4c4a66b79586ad8f72520312ee763a372878ba9. -/
lemma wing_m (x y:Single N):tickA N x y=if x=y ∧ x.1.2∈plusHalf then 1 else 0:=by
 change cutM _ (helix N x) (helix N y) = _; rw [cutM, Matrix.diagonal_apply]; simp [upperP,helix, Matrix.diagonal_apply]; grind -- tune order
-- false create bar from plus, true remove (-) from minus
def signW(a:Wing): Bool := decide (a.a ∉plusHalf)
lemma hinge (o:Site N)(z:Cover)(a:Wing)(U:Bkg (More N))(p:E): acts (tickA N) (hint o z a U p)= if signW a then 0 else hint o z a U p:=by
 have he(i:Slot):acts (tickA N) (basisKet ((hub a o z).1,i))= if signW a then 0 else basisKet ((hub a o z).1,i):=by
    apply PiLp.ext; intro j; rw [basis_act,wing_m]; by_cases h:j=((hub a o z).1,i) <;> by_cases l: a.a∈plusHalf<;> first|simp only [h]; simp [hub,basis_apply,signW,h,l]|simp [h,l,signW,basis_apply]
    exact h
 unfold hint; rw [tint,map_smul,map_sum]; simp_rw [map_smul,he]; split_ifs with u; simp; rfl -- tune

section
variable {n:Type*}[LinearOrder n][Fintype n]

/- Exact source-body slice YM/CF/Emu/Fez.lean:24-24, SHA256 f656ce741a98f93d26bbdd5775a15537ce5507e9d8c66be204727b46bf5ad21d. -/
def KeyT(i:Reader0 n)(Q:Op n):Prop:= acts Q i.2= if i.1 then 0 else i.2

end

/- Exact source-body slice YM/CF/Emu/Town.lean:11-15, SHA256 b448ed64c62d9b19595f6a1c41503979f997fdf218d1849a88a1ce27cb6476c0. -/
abbrev TagT:= Cover × Wing
def gain(R:ℝ):ℂ:= (Real.sqrt (R^3):ℝ)
def nac(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(a:TagT):Reader0 (Single N) := let b:= signW a.2; let x:=gain R • hint o a.1 a.2 U t; (b,if b then -x else x)
lemma nac_k(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(a:TagT):KeyT (nac o U t R a) (tickA N):=by
 unfold KeyT nac; dsimp only; split_ifs with g; rw [map_neg,map_smul,hinge,if_pos g,smul_zero,neg_zero]; rw [map_smul,hinge,if_neg g]

section
variable {α n:Type*}[LinearOrder n][Fintype n]

/- Exact source-body slice YM/CF/Emu/Fame.lean:42-42, SHA256 8f70d7ca1889591361238338a23dff305cefe3f8bd8b1988593b8b763ad02440. -/
def train(F:α→ Reader0 n)(L:List α):= rollC ton (L.map F)

end

variable {α:Type*}

/- Exact source-body slice YM/CF/Emu/Law.lean:14-16, SHA256 860dd6995da2ddbf91e26ead8a239662ef02a5c4242f296d6c46c376c223a8ea. -/
def zoneA(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(z:α→TagT)(L:List α):=Emu.train (fun x=>nac o U t R (z x)) L
def matchF(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(z:α→TagT)(L:List α)(q:Wave (Single N)):ℂ:=inner ℂ (mateK N) (acts (zoneA o U t R z L) q)
def wall(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(z:α→TagT)(L:List α)(q:Wave (Single N))(x:ℂ):= matchF o U t R z L q-inner ℂ (mateK N) q*x

end YM.CF.Emu

#print axioms YM.CF.Emu.tint
#print axioms YM.CF.Emu.wing_m
#print axioms YM.CF.Emu.hinge
#print axioms YM.CF.Emu.nac_k
