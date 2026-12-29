import XuGap.ActualStationaryUnitaryWordDerivs948

/-! Uniform polynomial occurrence bound for the actual nonlinear
stationary path, using norm-one original link factors. -/
noncomputable section
namespace XuGap.ActualStationaryUnitaryWordBounds948
open XuGap.ActualStationaryUnitaryWordDerivs948
variable {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]

omit [NormedAlgebra ℝ A] in theorem first_bound (p:List (LinkJet (A:=A))) (t M:ℝ) (hM:0≤M)
    (h:∀ e∈p,‖e.f t‖≤1) (h1:∀ e∈p,‖e.d1 t‖≤M):
    ‖first p t‖≤(p.length:ℝ)*M:=by
  induction p with
  | nil => simp [first]
  | cons e p ih =>
    have hh:=fun a ha=>h a (List.mem_cons_of_mem e ha)
    have hd:=ih hh (fun a ha=>h1 a (by simp [ha]))
    have hword:=word_bound p t hh
    change ‖e.d1 t*word p t+e.f t*first p t‖≤((p.length+1:ℕ):ℝ)*M
    calc
      _≤‖e.d1 t*word p t‖+‖e.f t*first p t‖:=norm_add_le _ _
      _≤M*1+1*((p.length:ℝ)*M):=add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul (h1 e (by simp)) hword (norm_nonneg _) hM))
        ((norm_mul_le _ _).trans (mul_le_mul (h e (by simp)) hd (norm_nonneg _) (by norm_num)))
      _=_:=by push_cast; ring

omit [NormedAlgebra ℝ A] in theorem second_bound (p:List (LinkJet (A:=A))) (t M:ℝ) (hM:0≤M)
    (h:∀ e∈p,‖e.f t‖≤1) (h1:∀ e∈p,‖e.d1 t‖≤M) (h2:∀ e∈p,‖e.d2 t‖≤M^2):
    ‖second p t‖≤((p.length:ℝ)*M)^2:=by
  induction p with
  | nil => simp [second]
  | cons e p ih =>
    have hh:=fun a ha=>h a (List.mem_cons_of_mem e ha)
    have hh1:=fun a ha=>h1 a (List.mem_cons_of_mem e ha)
    have hd:=ih hh hh1 (fun a ha=>h2 a (by simp [ha]))
    have hfirst:=first_bound p t M hM hh hh1
    have hword:=word_bound p t hh
    change ‖e.d2 t*word p t+2 • (e.d1 t*first p t)+e.f t*second p t‖≤(((p.length+1:ℕ):ℝ)*M)^2
    calc
      _≤‖e.d2 t*word p t‖+‖2 • (e.d1 t*first p t)‖+‖e.f t*second p t‖:=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _≤M^2*1+2*(M*((p.length:ℝ)*M))+1*(((p.length:ℝ)*M)^2):=by
        apply add_le_add _ ((norm_mul_le _ _).trans (mul_le_mul (h e (by simp)) hd (norm_nonneg _) (by norm_num)))
        apply add_le_add ((norm_mul_le _ _).trans (mul_le_mul (h2 e (by simp)) hword (norm_nonneg _) (sq_nonneg _)))
        rw [two_nsmul]
        exact (norm_add_le _ _).trans (by
          have hb:‖e.d1 t*first p t‖≤M*((p.length:ℝ)*M):=
            (norm_mul_le _ _).trans (mul_le_mul (h1 e (by simp)) hfirst (norm_nonneg _) hM)
          linarith)
      _=_:=by push_cast; ring

omit [NormedAlgebra ℝ A] in theorem third_bound (p:List (LinkJet (A:=A))) (t M:ℝ) (hM:0≤M)
    (h:∀ e∈p,‖e.f t‖≤1) (h1:∀ e∈p,‖e.d1 t‖≤M)
    (h2:∀ e∈p,‖e.d2 t‖≤M^2) (h3:∀ e∈p,‖e.d3 t‖≤M^3):
    ‖third p t‖≤((p.length:ℝ)*M)^3:=by
  induction p with
  | nil => simp [third]
  | cons e p ih =>
    have hh:=fun a ha=>h a (List.mem_cons_of_mem e ha)
    have hh1:=fun a ha=>h1 a (List.mem_cons_of_mem e ha)
    have hh2:=fun a ha=>h2 a (List.mem_cons_of_mem e ha)
    have hd:=ih hh hh1 hh2 (fun a ha=>h3 a (by simp [ha]))
    have hf:=first_bound p t M hM hh hh1
    have hs:=second_bound p t M hM hh hh1 hh2
    have hword:=word_bound p t hh
    have hA:‖e.d3 t*word p t‖≤M^3:=(norm_mul_le _ _).trans (by
      simpa using mul_le_mul (h3 e (by simp)) hword (norm_nonneg _) (pow_nonneg hM 3))
    have hB:‖e.d2 t*first p t‖≤M^2*((p.length:ℝ)*M):=
      (norm_mul_le _ _).trans (mul_le_mul (h2 e (by simp)) hf (norm_nonneg _) (sq_nonneg _))
    have hC:‖e.d1 t*second p t‖≤M*(((p.length:ℝ)*M)^2):=
      (norm_mul_le _ _).trans (mul_le_mul (h1 e (by simp)) hs (norm_nonneg _) hM)
    have hD:‖e.f t*third p t‖≤((p.length:ℝ)*M)^3:=(norm_mul_le _ _).trans (by
      simpa using mul_le_mul (h e (by simp)) hd (norm_nonneg _) (by norm_num))
    have h3norm (v:A):‖3 • v‖≤3*‖v‖:=by
      rw [show (3:ℕ)•v=v+v+v by abel]
      exact (norm_add_le _ _).trans (by linarith [norm_add_le v v])
    change ‖e.d3 t*word p t+3 • (e.d2 t*first p t)+3 • (e.d1 t*second p t)+e.f t*third p t‖≤(((p.length+1:ℕ):ℝ)*M)^3
    calc
      _≤‖e.d3 t*word p t‖+‖3 • (e.d2 t*first p t)‖+‖3 • (e.d1 t*second p t)‖+‖e.f t*third p t‖:=
        (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
      _≤M^3+3*(M^2*((p.length:ℝ)*M))+3*(M*(((p.length:ℝ)*M)^2))+((p.length:ℝ)*M)^3:=
        add_le_add (add_le_add (add_le_add hA ((h3norm _).trans (mul_le_mul_of_nonneg_left hB (by norm_num))))
          ((h3norm _).trans (mul_le_mul_of_nonneg_left hC (by norm_num)))) hD
      _=_:=by push_cast; ring

end XuGap.ActualStationaryUnitaryWordBounds948
end
#print axioms XuGap.ActualStationaryUnitaryWordBounds948.first_bound
#print axioms XuGap.ActualStationaryUnitaryWordBounds948.second_bound
#print axioms XuGap.ActualStationaryUnitaryWordBounds948.third_bound
