import PhysicalSector.PointMoment
import PhysicalSector.Matrices
import PhysicalSector.FieldRank

/-! Lift the rank of a matrix of probes to almost every component of
any disintegration. No hypothesis on the short-distance limit of an
individual component enters this argument. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes Module
open scoped Topology ComplexConjugate
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

variable {M : Mixture} {o : Ops} {S : Schwinger} {P : Points}
    {D : Decomposition M.T}
    {G : D.Λ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ}

/-- The preimage of fields with vanishing time derivative in a sector. -/
def stationary (M : Mixture) (F : Sector M.T) : Submodule ℂ Label :=
  LinearMap.ker (F.field ∘ₗ M.T.der 0 ∘ₗ M.read)

theorem stationary_le (M : Mixture) (F : Sector M.T) :
    LinearMap.ker M.read ≤ stationary M F := by
  intro V h
  change F.field (M.T.der 0 (M.read V)) = 0
  rw [LinearMap.mem_ker.mp h, map_zero, map_zero]

theorem restricted_rank {H : Type} [AddCommGroup H] [Module ℂ H]
    (A : Label →ₗ[ℂ] H) (n d : ℕ) (V : Fin d → Label.dim n)
    (h : LinearIndependent ℂ fun j => A (V j)) :
    d + finrank ℂ ↥(LinearMap.ker A ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n) := by
  haveI := labelDim_finite n
  rw [← finrank_comap_subtype, ← LinearMap.ker_comp]
  exact independent_rank (A ∘ₗ (Label.dim n).subtype) V h

theorem stationary_rank (F : Sector M.T) (n d : ℕ) (V : Fin d → Label.dim n)
    (h : ∀ c : Fin d → ℂ, ∑ j, c j • F.field (M.T.der 0 (M.read (V j))) = 0 → c = 0) :
    d + finrank ℂ ↥(stationary M F ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n) := by
  let K := stationary M F
  have lin : LinearIndependent ℂ fun j => K.mkQ (V j) := by
    refine Fintype.linearIndependent_iff.mpr fun c z j => ?_
    simp only [← map_smul, ← map_sum] at z
    have t := (Submodule.Quotient.mk_eq_zero K).mp z
    change F.field (M.T.der 0 (M.read (∑ j, c j • (V j : Label)))) = 0 at t
    simp only [map_sum, map_smul] at t
    exact congrFun (h c t) j
  have r := restricted_rank K.mkQ n d V lin
  rwa [Submodule.ker_mkQ] at r

set_option maxHeartbeats 1000000 in
theorem rank_ae (b : Built S P o M) (op : Operators M.T) (hd : Decomposes D)
    (hc : ∀ᵐ a ∂D.μ, ∀ k (V : Fin k → Label), Continues (D.F a).theory (fun j => M.read (V j)) (G a k V))
    (test : MixedRank P o) (n : ℕ) :
    ∀ᵐ a ∂D.μ, finrank ℂ ↥(stationary M (D.F a) ⊓ Label.dim n) ≤
      finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
  obtain ⟨d, A, size, det, ex⟩ := test n
  choose V W x hx est using fun q : ℕ => ex (1 / ((q : ℝ) + 1)) (by positivity)
  let B (q : ℕ) (i j : Fin d) := ![W q i, o.der 0 (V q j)]
  let U (q : ℕ) (a : D.Λ) (i j : Fin d) := G a 2 (B q i j)
  let Y (q : ℕ) (a : D.Λ) := Matrix.of fun i j => U q a i j (euclid (x q i))
  have bounds (q : ℕ) (i j : Fin d) :
      Integrable (fun a => ‖Y q a i j - A i j‖^2) D.μ ∧
        (∫ a, ‖Y q a i j - A i j‖^2 ∂D.μ) < 1 / ((q : ℝ) + 1) := by
    have v := sharp_variance b op hd hc (B q i j) (hx q i).1 (hx q i)
      (t := 0) (by funext i μ; simp [Recon.upAll]) 1 (A i j)
    simp only [one_mul, norm_one, one_pow] at v
    exact ⟨v.1, v.2.trans_lt (est q i j)⟩
  filter_upwards [hc, nonsingular Y A det bounds] with a c ⟨q, hq⟩
  have con (i j : Fin d) : Continues (D.F a).theory
      ![M.read (W q i), M.T.der 0 (M.read (V q j))] (U q a i j) := by
    have r := c 2 (B q i j)
    have e : (fun k => M.read (B q i j k)) = ![M.read (W q i), M.T.der 0 (M.read (V q j))] := by
      funext k
      fin_cases k <;> simp [B, ← b.der]
    rwa [e] at r
  suffices d + finrank ℂ ↥(stationary M (D.F a) ⊓ Label.dim n) ≤
      d + finrank ℂ ↥(freeNull ⊓ Label.dim n) from Nat.le_of_add_le_add_left this
  refine le_trans (stationary_rank (D.F a) n d (V q) ?_) size
  intro c z
  apply Matrix.eq_zero_of_mulVec_eq_zero hq
  funext i
  change ∑ j, U q a i j (euclid (x q i)) * c j = 0
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
    (relation (T := (D.F a).theory) (V := fun j => M.T.der 0 (M.read (V q j)))
      (W := M.read (W q i)) (F := U q a i) (c := c) (con i) z (hx q i).1)

/-- The dimension bound on null fields and the identification of fields
in individual sectors follow from the same estimate. -/
theorem faithful_of_ranks (b : Built S P o M) (hd : Decomposes D)
    (bound : ∀ n, ∀ᵐ a ∂D.μ, finrank ℂ ↥(stationary M (D.F a) ⊓ Label.dim n) ≤
      finrank ℂ ↥(freeNull ⊓ Label.dim n))
    (equations : ∀ n, finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ ↥(null P ⊓ Label.dim n)) :
    (∀ n, finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim n) = finrank ℂ ↥(freeNull ⊓ Label.dim n)) ∧
    ∀ᵐ a ∂D.μ, stationary M (D.F a) = LinearMap.ker M.read ∧
      NoNumber (D.F a).theory ∧ FieldInjective (D.F a).theory := by
  haveI := D.prob
  have ranks := ae_all_iff.mpr bound
  constructor
  · intro n
    haveI := labelDim_finite n
    obtain ⟨a, ha⟩ := ranks.exists
    refine le_antisymm ((Submodule.finrank_mono
      (inf_le_inf_right (Label.dim n) (stationary_le M (D.F a)))).trans (ha n)) ?_
    rw [b.ker]
    exact equations n
  filter_upwards [ranks, hd.operators] with a h u
  have back : stationary M (D.F a) ≤ LinearMap.ker M.read := by
    intro V hV
    obtain ⟨n, hn⟩ := label_exists_dim V
    haveI := labelDim_finite n
    have le := inf_le_inf_right (Label.dim n) (stationary_le M (D.F a))
    have eq := Submodule.eq_of_le_of_finrank_le le
      ((h n).trans (by rw [b.ker]; exact equations n))
    have : V ∈ LinearMap.ker M.read ⊓ Label.dim n := eq.symm ▸ ⟨hV, hn⟩
    exact this.1
  refine ⟨le_antisymm back (stationary_le _ _), ?_, ?_⟩
  · intro V c e
    obtain ⟨V, rfl⟩ := b.onto V
    exact back (derivative_of_number u.fields e)
  · intro V z
    obtain ⟨V, rfl⟩ := b.onto V
    have h0 := field_zero u.fields _ z
    exact back (derivative_of_number u.fields (V := M.read V) (c := 0) (by simp [h0]))

theorem faithful (b : Built S P o M) (op : Operators M.T) (hd : Decomposes D)
    (hc : ∀ᵐ a ∂D.μ, ∀ k (V : Fin k → Label), Continues (D.F a).theory (fun j => M.read (V j)) (G a k V))
    (test : MixedRank P o)
    (equations : ∀ n, finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ ↥(null P ⊓ Label.dim n)) :
    (∀ n, finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim n) = finrank ℂ ↥(freeNull ⊓ Label.dim n)) ∧
    ∀ᵐ a ∂D.μ, stationary M (D.F a) = LinearMap.ker M.read ∧
      NoNumber (D.F a).theory ∧ FieldInjective (D.F a).theory := by
  exact faithful_of_ranks b hd (rank_ae b op hd hc test) equations

#print axioms PhysicalSector.stationary
#print axioms PhysicalSector.stationary_le
#print axioms PhysicalSector.restricted_rank
#print axioms PhysicalSector.stationary_rank
#print axioms PhysicalSector.rank_ae
#print axioms PhysicalSector.faithful_of_ranks
#print axioms PhysicalSector.faithful
end PhysicalSector
