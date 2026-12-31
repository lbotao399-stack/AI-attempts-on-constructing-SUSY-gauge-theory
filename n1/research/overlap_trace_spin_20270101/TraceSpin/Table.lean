import Recon.Proof.FreeFacts

/-! The three weight (0,1) entries at doubled dimension seven. The left Weyl element and one right unipotent single out the dotted spinor. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
namespace TraceSpin

set_option maxRecDepth 6000

def U := Tab.tw 1 2 (mo 0 0 0 1) (mo 1 1 0 0)
def V := Tab.tw 1 3 (mo 0 0 0 1) (mo 0 0 1 1)
def W := Tab.tw 1 3 (mo 0 0 1 0) (mo 0 0 0 2)

theorem entries : L2 7 1 (· == 0) =
    [((1, 0, 0, 0, 1), 2, 1, 1, 0, 0), ((1, 0, 0, 0, 1), 3, 0, 0, 1, 1),
     ((1, 0, 0, 1, 0), 3, 0, 0, 0, 2)] := by decide +kernel

theorem expand {x : Alg} (h : x ∈ Low 7) (hr : RW 1 x) (hl : LW 0 x) :
    ∃ a b c : ℂ, x = a • U + b • V + c • W := by
  let M : Submodule ℂ Alg :=
    { carrier := {y | ∃ a b c : ℂ, y = a • U + b • V + c • W}
      zero_mem' := ⟨0,0,0,by simp⟩
      add_mem' := by
        rintro x y ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
        exact ⟨a+d,b+e,c+f,by simp only [add_smul]; abel⟩
      smul_mem' := by
        rintro r x ⟨a,b,c,rfl⟩
        exact ⟨r*a,r*b,r*c,by simp only [smul_add, smul_smul]⟩ }
  refine table_lw (M := M) sorted (by decide) h hr hl ?_ ?_
  · rw [entries]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1,0,0,by simp only [one_smul,zero_smul,add_zero]; exact two_ty ..⟩
    · exact ⟨0,1,0,by simp only [one_smul,zero_smul,add_zero,zero_add]; exact two_ty ..⟩
    · exact ⟨0,0,1,by simp only [one_smul,zero_smul,add_zero,zero_add]; exact two_ty ..⟩
  · rw [show L3 7 1 (· == 0) = [] by decide +kernel]
    simp

theorem weyl : rotA (Sl2.wl, 1) U = -U ∧ rotA (Sl2.wl, 1) V = V ∧ rotA (Sl2.wl, 1) W = W := by
  simp only [U,V,W,rotA_tw,rS_wl_mo,pow_zero,pow_one,one_smul,neg_smul,tw_neg₂,and_self]

theorem raise : rotA (1, Sl2.up 1) V = V - chi ∧ rotA (1, Sl2.up 1) W = W - chi := by
  rw [chi_eq,two_ty]
  simp only [V,W,rotA_tw,rS_up_mo]
  simp only [mo,pow_zero,pow_one,one_mul,mul_one,one_smul,sub_mul,
    ← sq (μb 1),tw_sub₁,tw_sub₂,and_self]

theorem unique {x : Alg} (h : x ∈ Low 7) (hr : RW 1 x) (hl : LW 0 x)
    (w : rotA (Sl2.wl,1) x = x) (u : rotA (1,Sl2.up 1) x = x) :
    ∃ b : ℂ, x = b • (V-W) := by
  obtain ⟨a,b,c,rfl⟩ := expand h hr hl
  rw [map_add,map_add,map_smul,map_smul,map_smul,weyl.1,weyl.2.1,weyl.2.2,smul_neg] at w
  have az : a • U = 0 := by
    exact (self_eq_neg ℂ Alg).1 (add_right_cancel (add_right_cancel w)).symm
  rw [az,zero_add] at u ⊢
  rw [map_add,map_smul,map_smul,raise.1,raise.2,smul_sub,smul_sub] at u
  have d : (b+c) • chi = 0 := by
    rw [add_smul]
    have e : b • V + c • W - (b • chi + c • chi) = b • V + c • W := by
      calc
        _ = b • V - b • chi + (c • W - c • chi) := by abel
        _ = _ := u
    exact sub_eq_self.mp e
  have z := (smul_eq_zero.mp d).resolve_right (chi' sorted).ne
  refine ⟨b,?_⟩
  have k : c = -b := eq_neg_of_add_eq_zero_left ((add_comm c b).trans z)
  rw [k,neg_smul,smul_sub,sub_eq_add_neg]

end TraceSpin

#print axioms TraceSpin.entries
#print axioms TraceSpin.expand
#print axioms TraceSpin.weyl
#print axioms TraceSpin.raise
#print axioms TraceSpin.unique
