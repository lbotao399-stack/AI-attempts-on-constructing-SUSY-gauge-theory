import XuGap.ActualStationaryCurvedPath948

/-! Literal arbitrary-background path mark bound. True U and U^{-1}
are norm-one on original SU2 links; repeated marks retain order. -/
noncomputable section
namespace XuGap.ActualStationaryCurvedPathBound948
open scoped Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948 XuGap.ActualStationaryCurvedPath948
open NormedSpace

theorem edge_bound (U V:LinkBase) (A:LinkLog) (M:ℝ) (hM:0≤M)
    (hu:∀ x i,‖U x i‖≤1) (hv:∀ x i,‖V x i‖≤1) (ha:∀ x i,‖A x i‖≤M)
    (k:ℕ) (x:Site) (s:Step) :
    ‖edgeJet U V A k 0 x s‖≤M^k := by
  by_cases ht:s.2
  · simp only [edgeJet,ht,if_true,zero_smul,exp_zero,one_mul]
    calc
      _ ≤ ‖U x s.1‖*‖(A x s.1)^k‖ := norm_mul_le _ _
      _ ≤ 1*M^k := mul_le_mul (hu _ _) ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (ha _ _) k))
        (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  · simp only [edgeJet,ht,if_false,zero_smul,exp_zero,one_mul]
    calc
      _ ≤ ‖(-A (x+stepVector s) s.1)^k‖*‖V (x+stepVector s) s.1‖ := norm_mul_le _ _
      _ ≤ M^k*1 := mul_le_mul ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (by simpa using ha (x+stepVector s) s.1) k))
        (hv _ _) (norm_nonneg _) (pow_nonneg hM _)
      _ = _ := mul_one _

theorem curved_bounds (U V:LinkBase) (A:LinkLog) (M:ℝ) (hM:0≤M)
    (hu:∀ x i,‖U x i‖≤1) (hv:∀ x i,‖V x i‖≤1) (ha:∀ x i,‖A x i‖≤M)
    (x:Site) (p:List Step) :
    ‖pathJ0 U V A x p 0‖≤1 ∧ ‖pathJ1 U V A x p 0‖≤(p.length:ℝ)*M ∧
    ‖pathJ2 U V A x p 0‖≤(p.length:ℝ)^2*M^2 := by
  induction p generalizing x with
  | nil=>simp [pathJ0,pathJ1,pathJ2]
  | cons s p ih=>
    obtain ⟨h0,h1,h2⟩:=ih (x+stepVector s)
    have b0 : ‖edgeJet U V A 0 0 x s‖≤1 := by simpa using edge_bound U V A M hM hu hv ha 0 x s
    have b1 : ‖edgeJet U V A 1 0 x s‖≤M := by simpa using edge_bound U V A M hM hu hv ha 1 x s
    have b2 := edge_bound U V A M hM hu hv ha 2 x s
    simp only [pathJ0,pathJ1,pathJ2,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine ⟨?_,?_,?_⟩
    · exact (norm_mul_le _ _).trans ((mul_le_mul b0 h0 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
    · have h01 := (norm_mul_le (edgeJet U V A 1 0 x s) (pathJ0 U V A (x+stepVector s) p 0)).trans (mul_le_mul b1 h0 (norm_nonneg _) hM)
      have h10 := (norm_mul_le (edgeJet U V A 0 0 x s) (pathJ1 U V A (x+stepVector s) p 0)).trans (mul_le_mul b0 h1 (norm_nonneg _) (by norm_num))
      exact (norm_add_le _ _).trans (by nlinarith)
    · have h02 := (norm_mul_le (edgeJet U V A 2 0 x s) (pathJ0 U V A (x+stepVector s) p 0)).trans (mul_le_mul b2 h0 (norm_nonneg _) (by positivity))
      have h11 := (norm_mul_le (edgeJet U V A 1 0 x s) (pathJ1 U V A (x+stepVector s) p 0)).trans (mul_le_mul b1 h1 (norm_nonneg _) hM)
      have h20 := (norm_mul_le (edgeJet U V A 0 0 x s) (pathJ2 U V A (x+stepVector s) p 0)).trans (mul_le_mul b0 h2 (norm_nonneg _) (by norm_num))
      calc
        _ ≤ ‖edgeJet U V A 2 0 x s*pathJ0 U V A (x+stepVector s) p 0‖+
            ‖2 • (edgeJet U V A 1 0 x s*pathJ1 U V A (x+stepVector s) p 0)‖+
            ‖edgeJet U V A 0 0 x s*pathJ2 U V A (x+stepVector s) p 0‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ _ := by
          have b : ‖2 • (edgeJet U V A 1 0 x s*pathJ1 U V A (x+stepVector s) p 0)‖≤
            (2:ℕ)*‖edgeJet U V A 1 0 x s*pathJ1 U V A (x+stepVector s) p 0‖ := norm_nsmul_le
          push_cast at b
          nlinarith

end XuGap.ActualStationaryCurvedPathBound948
end
#print axioms XuGap.ActualStationaryCurvedPathBound948.edge_bound
#print axioms XuGap.ActualStationaryCurvedPathBound948.curved_bounds
