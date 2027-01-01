import TraceSpin.Scalar

/-! The two-letter classification, including the absence of triples, at doubled dimension six. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
namespace TraceSpin

open GoT

theorem letter {t : Ty} (g : t.Good) (h : t.wt ≤ 3) :
    (∃ i, t.1 = 0 ∧ pol t.2 = μ i) ∨ (∃ i, t.1 = 1 ∧ pol t.2 = μb i) := by
  obtain ⟨x,hx,rfl⟩ := mem_tys (by decide) g h
  rw [show tys 3 = [(0,0,1,0,0),(0,1,0,0,0),(1,0,0,0,1),(1,0,0,1,0)] by decide +kernel] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact Or.inl ⟨1, rfl, by simp [Nu.ty,ty,pol_eq]⟩
  · exact Or.inl ⟨0, rfl, by simp [Nu.ty,ty,pol_eq]⟩
  · exact Or.inr ⟨1, rfl, by simp [Nu.ty,ty,pol_eq]⟩
  · exact Or.inr ⟨0, rfl, by simp [Nu.ty,ty,pol_eq]⟩

def project (x : Alg) := x + rotA (-1,1) x

theorem projected (g : SL2 × SL2) {x : Alg} (hx : x ∈ Low 6) :
    rotA g (project x) = project x := by
  have h := low_contr (by decide) hx
  clear hx
  induction h using Submodule.span_induction with
  | zero => simp [project]
  | add x y _ _ ex ey =>
    rw [show project (x+y) = project x + project y by simp only [project,map_add]; abel,
      map_add,ex,ey]
  | smul a x _ e =>
    rw [show project (a • x) = a • project x by simp only [project,map_smul,smul_add],
      map_smul,e]
  | mem x h =>
    rcases h with ⟨s,t,h,k,w,rfl⟩|⟨s,t,r,h,k,j,w,rfl⟩
    · have a := good_wt h
      have b := good_wt k
      rw [two_eq]
      rcases letter (t := s) h (show (s.nm 0).wt ≤ 3 by omega) with ⟨i,e,p⟩|⟨i,e,p⟩ <;>
        rcases letter (t := t) k (show (t.nm 0).wt ≤ 3 by omega) with ⟨j,f,q⟩|⟨j,f,q⟩ <;>
        rw [project,e,f,p,q]
      · have r := left_mass (s := 0) (by decide) μ i j fix_plus
        rw [r (-1,1),map_add,r g]
      · rw [rotA_tw 0 1 _ _ (-1,1),central,rS_μb_left,tw_neg₁,add_neg_cancel,map_zero]
      · rw [rotA_tw 1 0 _ _ (-1,1),central,rS_μb_left,tw_neg₂,add_neg_cancel,map_zero]
      · have r := left_mass (s := 1) (by decide) μb i j fix_minus
        rw [r (-1,1),map_add,r g]
    · have a := good_wt h
      have b := good_wt k
      have c := good_wt j
      omega

end TraceSpin

#print axioms TraceSpin.letter
#print axioms TraceSpin.projected
