import ActualNativeFiniteOrderedProductJetCap432
namespace Step17Source.Occupied.Marked
noncomputable section
variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

/-- Uniform ordered product jet cap. The multiplication order is the
literal list order; no commutativity or diagonalization is needed. -/
theorem actualNativeOrderedListJetCap432 (L:List (ℝ→A)) (x:ℝ) (B C:ℝ)
    (hB:0≤B)(hC:0≤C)
    (hf:∀f∈L,ContDiffAt ℝ 2 f x)
    (hn:∀f∈L,‖f x‖≤1)
    (hd:∀f∈L,‖deriv f x‖≤B)
    (hdd:∀f∈L,‖iteratedDeriv 2 f x‖≤C):
    ContDiffAt ℝ 2 L.prod x ∧ ‖L.prod x‖≤1 ∧
    ‖deriv L.prod x‖≤B*(L.length:ℝ) ∧
    ‖iteratedDeriv 2 L.prod x‖≤C*(L.length:ℝ)+B^2*(L.length:ℝ)^2:=by
  induction L with
  | nil =>
    simp only [List.prod_nil,List.length_nil,Nat.cast_zero,mul_zero,zero_pow (by norm_num: (2:ℕ)≠0),add_zero,
      Pi.one_apply,norm_one,le_refl,true_and]
    have h1 : ContDiffAt ℝ 2 (fun _:ℝ => (1:A)) x := contDiffAt_const
    simpa [Pi.one_def,deriv_const,iteratedDeriv_const] using h1
  | cons f L ih =>
    have hf0:=hf f (List.mem_cons_self)
    have hfn:=hn f (List.mem_cons_self)
    have hfd:=hd f (List.mem_cons_self)
    have hfdd:=hdd f (List.mem_cons_self)
    obtain ⟨hg,hgn,hgd,hgdd⟩:=ih
      (fun g hg=>hf g (List.mem_cons_of_mem _ hg))
      (fun g hg=>hn g (List.mem_cons_of_mem _ hg))
      (fun g hg=>hd g (List.mem_cons_of_mem _ hg))
      (fun g hg=>hdd g (List.mem_cons_of_mem _ hg))
    have hL:0≤(L.length:ℝ):=by positivity
    have hbg:0≤B*(L.length:ℝ):=mul_nonneg hB hL
    have hcg:0≤C*(L.length:ℝ)+B^2*(L.length:ℝ)^2:=by positivity
    obtain ⟨h1,h2,h3⟩:=actualNativeNormProductJetCap432 hf0 hg hfn hgn hB hbg hC hcg hfd hgd hfdd hgdd
    rw [List.prod_cons]
    refine ⟨hf0.mul hg,h1,?_,?_⟩
    · simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      nlinarith only [h2]
    · simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      nlinarith only [h3,sq_nonneg B]
#print axioms actualNativeOrderedListJetCap432
end
end Step17Source.Occupied.Marked
