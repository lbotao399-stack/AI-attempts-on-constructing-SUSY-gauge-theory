import Recon.Stmt.FreeScalar
import Recon.Proof.ProductSum
/-! The nodes `Contract`, `ContractK`. -/
noncomputable section
open LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel Recon.Free
namespace Recon.FreeP
theorem aux (a b c d : Alg) : -b - -c - (-a - -d) = a + c + (-b + -d) := by abel
theorem contract : Contract := by
  intro α n u x hx
  rw [fl_eq, C0, Fintype.sum_prod_type, map_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [Fbar_neg, lam_neg, map_sub, Q_lF, Q_lF]
  simp only [map_sub, LinearMap.sub_apply, term_ev _ _ _ _ _ _ hx, term_od _ _ _ _ _ _ hx, map_mul, map_pow, r0μ, r0b, Matrix.cons_val_one, Matrix.head_cons]
  change _ = (Fbar c _ * _ + lam c _ * _) + (-Fbar c _ * _ + -lam c _ * _)
  rw [neg_mul, neg_mul]
  exact aux _ _ _ _

theorem contractK : ContractK := by
  intro α n u x hx
  have a (l l' l'' : Lett) : (od l' * od l'' * ev l : Alg) = ev l * (od l' * od l'') := by rw [mul_assoc, ← ev_od, ← mul_assoc, ← ev_od, mul_assoc]
  have b (l l' l'' : Lett) : (od l * (ev l' * od l'') : Alg) = -(ev l' * (od l'' * od l)) := by rw [← mul_assoc, ← ev_od, mul_assoc, od_od, mul_neg]
  have k : Q α sK = ∑ c : Fin 3, ev (Pi.single c (μ α * μ 1, 0)) * (od (Pi.single (c + 1) (μ 1, 0)) * od (Pi.single (c + 2) (μ 1, 0))) := by
    rw [sK, mul_assoc, Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, zero_add, zero_add]
    unfold lam
    rw [Q_od, Q_od, Q_od', m1s, m1s, m1s, mul_add, neg_add, mul_neg, neg_neg, b, neg_neg, ← mul_assoc (od _) (od _) (ev _), a]; abel
  rw [k, map_sum, LinearMap.sum_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [termK _ _ _ _ _ _ _ _ _ hx, r0μ, ← mul_assoc]; rfl
end Recon.FreeP
theorem Recon.Free.contract' : Contract := Recon.FreeP.contract
theorem Recon.Free.contractK : ContractK := Recon.FreeP.contractK
