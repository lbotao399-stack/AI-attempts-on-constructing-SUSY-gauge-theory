import SmrBound

/-!
# The pairing of two approximable sections, even of different word lengths
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

variable {D : Decomposition T}

def Approx (D : Decomposition T) (v : T.H) (w : ∀ x, (D.F x).H) : Prop :=
  ∃ X : ℕ → Combo T, (∀ n, X n ∈ cpt T) ∧
    Tendsto (fun n => pkt (whole T) (X n)) atTop (𝓝 v) ∧
      ∀ᵐ x ∂D.μ, Tendsto (fun n => pkt (D.F x) (X n)) atTop (𝓝 (w x))

theorem difference (h : Fields T) (a : Averages D)
    (f : ∀ᵐ x ∂D.μ, Fields (D.F x).theory)
    {X X' Y Y' : Combo T} (p : X ∈ cpt T) (p' : X' ∈ cpt T) (q : Y ∈ cpt T) (q' : Y' ∈ cpt T) :
    (∫ u, ‖⟪pkt (D.F u) X,pkt (D.F u) Y⟫_ℂ - ⟪pkt (D.F u) X',pkt (D.F u) Y'⟫_ℂ‖ ∂D.μ) ≤
      ‖pkt (whole T) X - pkt (whole T) X'‖ * ‖pkt (whole T) Y‖ +
      ‖pkt (whole T) X'‖ * ‖pkt (whole T) Y - pkt (whole T) Y'‖ := by
  have r := (cpt T).sub_mem p p'
  have s := (cpt T).sub_mem q q'
  have i := ((average h a f q p).1.sub (average h a f q' p').1).norm
  have j := (average h a f q r).1.norm
  have k := (average h a f s p').1.norm
  have z := add_le_add (first_moment h a f r q) (first_moment h a f p' s)
  rw [pkt_sub,pkt_sub] at z
  refine le_trans ?_ ((integral_add j k).le.trans z)
  refine integral_mono i (j.add k) (fun u => ?_)
  change ‖⟪pkt (D.F u) X,pkt (D.F u) Y⟫_ℂ - ⟪pkt (D.F u) X',pkt (D.F u) Y'⟫_ℂ‖ ≤
    ‖⟪pkt (D.F u) (X - X'),pkt (D.F u) Y⟫_ℂ‖ +
    ‖⟪pkt (D.F u) X',pkt (D.F u) (Y - Y')⟫_ℂ‖
  rw [pkt_sub,pkt_sub,inner_sub_left,inner_sub_right]
  simpa only [dist_eq_norm] using dist_triangle
    ⟪pkt (D.F u) X,pkt (D.F u) Y⟫_ℂ ⟪pkt (D.F u) X',pkt (D.F u) Y⟫_ℂ
      ⟪pkt (D.F u) X',pkt (D.F u) Y'⟫_ℂ

theorem pair_limit (h : Fields T) (a : Averages D)
    (f : ∀ᵐ x ∂D.μ, Fields (D.F x).theory)
    {v z : T.H} {w y : ∀ x, (D.F x).H} (u : Approx D v w) (b : Approx D z y) :
    Integrable (fun x => ⟪w x,y x⟫_ℂ) D.μ ∧
      ∫ x, ⟪w x,y x⟫_ℂ ∂D.μ = ⟪v,z⟫_ℂ := by
  obtain ⟨X,p,r,rx⟩ := u
  obtain ⟨Y,q,s,sx⟩ := b
  refine limit_average (u := fun n x => ⟪pkt (D.F x) (X n),pkt (D.F x) (Y n)⟫_ℂ)
    (fun n => (average h a f (q n) (p n)).1) ?_ ?_ ?_
  · filter_upwards [rx,sx] with x l m
    exact l.inner m
  · exact (r.inner s).congr fun n => (average h a f (q n) (p n)).2.symm
  intro ε e
  have fst : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have snd : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have m := (((r.comp fst).sub (r.comp snd)).norm.mul (s.comp fst).norm).add
    ((r.comp snd).norm.mul ((s.comp fst).sub (s.comp snd)).norm)
  simp only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] at m
  obtain ⟨N,bN⟩ := eventually_atTop_prod_self'.mp (m.eventually (gt_mem_nhds e))
  exact ⟨N,fun i hi j hj => (difference h a f (p i) (p j) (q i) (q j)).trans
    (bN i hi j hj).le⟩

#print axioms ReconstructedSectors.Approx
#print axioms ReconstructedSectors.difference
#print axioms ReconstructedSectors.pair_limit
end ReconstructedSectors
