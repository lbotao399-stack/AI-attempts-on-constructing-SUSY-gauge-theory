import XuGap.ActualStationaryCountableMarkedProduct948

/-! True complete path radius including each raw curvature slot's
own loop radius, not merely projected endpoint/anchor. The original
length estimate r_out≤3r_left+r_right suffices for the exact same
absolute product bound. -/
noncomputable section
namespace XuGap.ActualStationaryCompletePathBudget948
open scoped BigOperators
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryCountableMarkedProduct948

theorem true_radius_weight (a x y z:ℝ) (ha:0≤a) (hx:0≤x) (hy:0≤y)
    (hz:0≤z) (h: z≤3*x+y):
    rootedWeight a z≤3*rootedWeight (3*a) x*rootedWeight a y := by
  have h1:=rootedWeight_mono a z (3*x+y) ha hz h
  have h2:=rootedWeight_add a (3*x) y (by positivity) hy
  have h3:rootedWeight a (3*x)≤3*rootedWeight (3*a) x:=by
    unfold rootedWeight
    rw [show a*(3*x)=(3*a)*x by ring]
    calc
      _≤(3*(1+x))*Real.exp ((3*a)*x):=mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _=_:=by ring
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (rootedWeight_nonneg _ _ hy))

theorem complete_path_product {L R:Type*} (A:L→ℂ) (B:R→ℂ)
    (ra:L→ℝ) (rb:R→ℝ) (rc:L×R→ℝ) (a:ℝ) (ha:0≤a)
    (hra:∀ l,0≤ra l) (hrb:∀ r,0≤rb r) (hrc:∀ t,0≤rc t)
    (hgeom:∀ t,rc t≤3*ra t.1+rb t.2)
    (hA:Summable (fun l=>rootedWeight (3*a) (ra l)*‖A l‖))
    (hB:Summable (fun r=>rootedWeight a (rb r)*‖B r‖)) :
    Summable (fun t:L×R=>rootedWeight a (rc t)*‖A t.1*B t.2‖) ∧
    (∑' t:L×R,rootedWeight a (rc t)*‖A t.1*B t.2‖)≤
      3*(∑' l,rootedWeight (3*a) (ra l)*‖A l‖)*(∑' r,rootedWeight a (rb r)*‖B r‖) := by
  let aa : L→ℝ:=fun l=>rootedWeight (3*a) (ra l)*‖A l‖
  let bb : R→ℝ:=fun r=>rootedWeight a (rb r)*‖B r‖
  have pa (l:L):0≤aa l:=mul_nonneg (rootedWeight_nonneg _ _ (hra l)) (norm_nonneg _)
  have pb (r:R):0≤bb r:=mul_nonneg (rootedWeight_nonneg _ _ (hrb r)) (norm_nonneg _)
  obtain ⟨hs,he⟩:=positive_product_sum aa bb pa pb hA hB
  have hmaj (t:L×R):rootedWeight a (rc t)*‖A t.1*B t.2‖≤3*(aa t.1*bb t.2):=by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (true_radius_weight a _ _ _ ha (hra _) (hrb _) (hrc _) (hgeom _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by unfold aa bb; ring)
  have hs' : Summable (fun t:L×R=>3*(aa t.1*bb t.2)):=hs.mul_left _
  have hu:=Summable.of_nonneg_of_le (fun t:L×R=>mul_nonneg (rootedWeight_nonneg _ _ (hrc t))
    (norm_nonneg _)) hmaj hs'
  exact ⟨hu,(hu.tsum_le_tsum hmaj hs').trans_eq (by rw [tsum_mul_left,he]; ring)⟩

end XuGap.ActualStationaryCompletePathBudget948
end

#print axioms XuGap.ActualStationaryCompletePathBudget948.true_radius_weight
#print axioms XuGap.ActualStationaryCompletePathBudget948.complete_path_product
