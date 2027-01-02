import ActualBufferedMarkSupport432
set_option autoImplicit false
namespace YM.CF.Vale
open Lattice Lat Cube
variable (m B L:Side)
def mesh (i:ℕ):Side:=m*L^i
lemma mesh_succ(i:ℕ):mesh m L (i+1)=mesh m L i*L:=by simp only [mesh,pow_succ']; ac_rfl -- tune
abbrev cell(i:ℕ):Side:=CSide (mesh m L i) B
lemma grows(i:ℕ):cell m B L (i+1)=cell m B L i * L:=by unfold cell CSide; rw [mesh_succ]; unfold More; ac_rfl
def apt(i:ℕ): Ratio (cell m B L i) (cell m B L (i+1)):= ⟨L, congrArg Subtype.val (grows m B L i)⟩
lemma val_e(i:ℕ): Even (cell m B L i).val:=by change Even ((mesh m L i).val*2*B.val); exact (even_two.mul_left _).mul_right _
lemma kint (i:ℕ): (More (cell m B L (i+1))).val=(More (cell m B L i)).val*L.val:=by
 rw [grows]; change (_*L.val)*2=_*2*L.val; ring
end YM.CF.Vale
#print axioms YM.CF.Vale.grows
#print axioms YM.CF.Vale.kint
