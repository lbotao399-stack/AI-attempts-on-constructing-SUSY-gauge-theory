import TraceSpin.Response

/-! At level six the even part for the left central sign consists of two invariant contractions. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
namespace TraceSpin

open GoT

def plus := Tab.tw 0 0 (μ 0) (μ 1)

theorem volume (s : Fin 4) (h : s < 2) (f : Fin 2 → Spin) (g : SL2) :
    Tab.tw s s (∑ j, g.1 0 j • f j) (∑ j, g.1 1 j • f j) =
      Tab.tw s s (f 0) (f 1) := by
  have d := g.property
  rw [Matrix.det_fin_two] at d
  have a := tw_swap s s (f 1) (f 0)
  rw [sn, if_pos ⟨h,h⟩,neg_one_smul] at a
  simp only [Fin.sum_univ_two,tw_add₁,tw_add₂,tw_smul₁,tw_smul₂,
    tw_same _ _ h,a,smul_zero,add_zero,zero_add]
  calc
    _ = (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) • Tab.tw s s (f 0) (f 1) := by module
    _ = _ := by rw [d, one_smul]

theorem fix_plus (g : SL2 × SL2) : rotA g plus = plus := by
  rw [plus,rotA_tw,rS_μ,rS_μ]
  exact volume _ (by decide) μ (g.1⁻¹)

theorem fix_minus (g : SL2 × SL2) : rotA g minus = minus := by
  rw [minus,rotA_tw,rS_μb,rS_μb]
  exact volume _ (by decide) μb (g.2⁻¹)

theorem left_mass {s : Fin 4} (h : s < 2) (p : Fin 2 → Spin) (i j : Fin 2)
    (k : ∀ g, rotA g (Tab.tw s s (p 0) (p 1)) = Tab.tw s s (p 0) (p 1))
    (g : SL2 × SL2) : rotA g (Tab.tw s s (p i) (p j)) = Tab.tw s s (p i) (p j) := by
  fin_cases i <;> fin_cases j
  · rw [tw_same _ _ h,map_zero]
  · exact k g
  · rw [tw_swap s s,map_smul]
    exact congrArg (sn s s • ·) (k g)
  · rw [tw_same _ _ h,map_zero]

theorem central (i : Fin 2) : rS (-1,1) (μ i) = - μ i := by
  rw [rS_μ]
  simp [Matrix.one_apply]

end TraceSpin

#print axioms TraceSpin.volume
#print axioms TraceSpin.fix_plus
#print axioms TraceSpin.fix_minus
#print axioms TraceSpin.left_mass
#print axioms TraceSpin.central
