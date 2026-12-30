import StripBound.Cutoff

/-! Cauchy–Schwarz for two whole words in the positive half. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
theorem two_rows (h : AtReflection D i) (g : Family D A) (hd : 0 < δ)
    (b : Settled D A i 𝒰) (hu : (𝒰 : Filter ℕ) ≤ atTop)
    (s : Slab A (tr.side i) δ μ 0 (tr.side i/2) u)
    (t : Slab A (tr.side i) δ μ 0 (tr.side i/2) v) :
    sizeAt D i 𝒰 (reflW D.θ μ u ++ v) ^ 2 ≤
      sizeAt D i 𝒰 (reflW D.θ μ u ++ u) * sizeAt D i 𝒰 (reflW D.θ μ v ++ v) := by
  refine schwarz (v := value D i 𝒰 (reflW D.θ μ v ++ u)) fun x y => ?_
  have r := h μ δ hd 2 ![u,v] (by
    intro j
    fin_cases j
    · exact half_ready g s
    · exact half_ready g t) ![x,y]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] at r
  rw [add_assoc (_ + _)]
  refine on_ray ((((b.cross g hd s s).const_mul (star x*x)).add
    ((b.cross g hd s t).const_mul (star x*y))).add
    (((b.cross g hd t s).const_mul (star y*x)).add
    ((b.cross g hd t t).const_mul (star y*y)))) ?_
  exact fun η he => hu (r η he)

theorem folded (h : AtReflection D i) (g : Family D A) (c : Conventions D)
    (b : Settled D A i 𝒰) (hu : (𝒰 : Filter ℕ) ≤ atTop) (hd : 0 < δ)
    (s : Slab A (tr.side i) δ μ (-(tr.side i/2)) 0 u)
    (t : Slab A (tr.side i) δ μ 0 (tr.side i/2) v) :
    sizeAt D i 𝒰 (u ++ v) ^ 2 ≤
      sizeAt D i 𝒰 (u ++ reflW D.θ μ u) * sizeAt D i 𝒰 (reflW D.θ μ v ++ v) := by
  have e := s.reflect (g.close μ)
  rw [neg_zero,neg_neg] at e
  have z := two_rows h g hd b hu e t
  rwa [reflW_reflW (fun p hp => c.theta_theta μ p.1 (g.ok _ (s.labels p hp)))] at z

theorem closed_rules (c : Conventions D) (g : Family D A)
    (z : AtSeam D i) (h : AtReflection D i) (b : Settled D A i 𝒰)
    (hu : (𝒰 : Filter ℕ) ≤ atTop) :
    Rules A D.a₀ (tr.side i) D.θ (sizeAt D i 𝒰) where
  pos _ := norm_nonneg _
  empty := le_of_tendsto
    (ultra_lim (hu (Eventually.of_forall (fun N => wordVal_nil D.R D.z i N)))).norm
    (Eventually.of_forall (fun N => wordVal_nil D.R D.z i N))
  closed := g.close
  twice μ V hv := c.theta_theta μ V (g.ok V hv)
  turn hd := turn_value c g z b hu hd
  fold hd _ _ _ := folded h g c b hu hd

#print axioms StripBound.two_rows
#print axioms StripBound.folded
#print axioms StripBound.closed_rules

end StripBound
end
