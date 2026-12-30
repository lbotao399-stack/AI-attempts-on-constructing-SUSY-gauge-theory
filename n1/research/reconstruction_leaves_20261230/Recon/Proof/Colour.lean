import Recon.Proof.WordTools

/-! # Node `Colour`: the maps of the free multiplet commute with the gauge group -/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

variable (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Alg)

theorem colour_rotA (g) : colour R (rotA g x) = rotA g (colour R x) :=
  alg_ext (φ := (colour R).comp (rotA g)) (ψ := (rotA g).comp (colour R))
    (fun _ _ => by simp only [AlgHom.comp_apply, colour_lam, rotA_lam, red_lam, map_sum, map_smul, map_zero, smul_zero, Finset.sum_const_zero])
    (fun _ _ => by simp only [AlgHom.comp_apply, colour_lamb, rotA_lamb, red_lamb, map_sum, map_smul, map_zero, smul_zero, Finset.sum_const_zero])
    (fun _ _ => by simp only [AlgHom.comp_apply, colour_Ff, rotA_Ff, red_Ff, map_sum, map_smul, map_zero, smul_zero, Finset.sum_const_zero])
    (fun _ _ => by simp only [AlgHom.comp_apply, colour_Fbar, rotA_Fbar, red_Fbar, map_sum, map_smul, map_zero, smul_zero, Finset.sum_const_zero]) x
theorem colour_red : colour R (red x) = red (colour R x) :=
  alg_ext (φ := (colour R).comp red) (ψ := red.comp (colour R))
    (fun _ _ => by simp only [AlgHom.comp_apply, colour_lam, rotA_lam, red_lam, map_sum, map_smul, map_zero, smul_zero, Finset.sum_const_zero])
    (fun _ _ => by simp only [AlgHom.comp_apply, colour_lamb, rotA_lamb, red_lamb, map_sum, map_smul, map_zero, smul_zero, Finset.sum_const_zero])
    (fun _ _ => by simp only [AlgHom.comp_apply, colour_Ff, rotA_Ff, red_Ff, map_sum, map_smul, map_zero, smul_zero, Finset.sum_const_zero])
    (fun _ _ => by simp only [AlgHom.comp_apply, colour_Fbar, rotA_Fbar, red_Fbar, map_sum, map_smul, map_zero, smul_zero, Finset.sum_const_zero]) x
theorem colour_sg (σ : ℂ) : colour R (sg σ x) = sg σ (colour R x) := sub_sg _ _ _ _
theorem colour_Qb (α) : colour R (Qb α x) = Qb α (colour R x) := by
  simpa using der_comp (isDer_Qb α) (isDer_Qb α) (fun x => colour_sg R x _) 1
    (fun _ _ => by simp [colour_lam]) (fun _ _ => by simp [colour_lamb, colour_Fbar])
    (fun _ _ => by simp [colour_Ff, colour_lam]) (fun _ _ => by simp [colour_Fbar]) x
theorem colour_Q (α) : colour R (Q α x) = Q α (colour R x) := by
  simpa using der_comp (isDer_Q α) (isDer_Q α) (fun x => colour_sg R x _) 1
    (fun _ _ => by simp [colour_lam, colour_Ff]) (fun _ _ => by simp [colour_lamb])
    (fun _ _ => by simp [colour_Ff]) (fun _ _ => by simp [colour_Fbar, colour_lamb]) x
theorem colour_hom : colour R (hom x) = hom (colour R x) := by
  simpa using der_comp isDer_hom isDer_hom (fun x => colour_sg R x _) 1
    (fun _ _ => by simp [colour_lam, colour_Ff]) (fun _ _ => by simp [colour_lamb])
    (fun _ _ => by simp [colour_Ff]) (fun _ _ => by simp [colour_Fbar, colour_lamb]) x
theorem colour_vf (p q) : colour R (vf p q x) = vf p q (colour R x) := by
  simpa using der_comp (isDer_vf p q) (isDer_vf p q) (fun x => colour_sg R x _) 1 (fun _ _ => by simp [colour_lam]) (fun _ _ => by simp [colour_lamb])
    (fun _ _ => by simp [colour_Ff]) (fun _ _ => by simp [colour_Fbar]) x

theorem colour' : Colour where
  rot g _ h := inv_map (fun R x => colour_rotA R x g) h
  red _ h := inv_map (fun R x => colour_red R x) h
  Qb α _ h := inv_map (fun R x => colour_Qb R x α) h
  Q α _ h := inv_map (fun R x => colour_Q R x α) h
  hom _ h := inv_map (fun R x => colour_hom R x) h
  vf p q _ h := inv_map (fun R x => colour_vf R x p q) h
  C0 := by rw [Free.C0, Finset.sum_sub_distrib]; exact sub_mem (dot_inv (vec_lam _) (vec_Fbar _)) (dot_inv (vec_lam _) (vec_Fbar _))
  chi := dot_inv (vec_lamb _) (vec_Fbar _)

example : Colour := colour'

end Recon.Free
#print axioms Recon.Free.colour'
