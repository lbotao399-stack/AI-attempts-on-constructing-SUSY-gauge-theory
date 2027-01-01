import ActualPortPairWaveProjectionDegree432
import ActualPortGrassmannFockNormalized432
/-! Multiplying by the fixed lower-chirality pair Gaussian cannot change
any coordinate containing the upper chirality except through lower-index
creations. Thus top coefficient only reads the rank-P filled line when
rank P equals upper-cardinality. This uses the actual finite CAR support,
not a positivity or phase choice. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators Topology
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 800000

def actualPortAboveAgree432(s:Finset n)(x y:Wave n):Prop:=∀t:Finset n,s⊆t→x.ofLp t=y.ofLp t

theorem actualPortPutAboveAgree432(s:Finset n)(i:n)(hi:i∉s)(x y:Wave n)
    (h:actualPortAboveAgree432 s x y):actualPortAboveAgree432 s (acts (put i) x) (acts (put i) y):=by
  intro t ht
  rw [put_row,put_row]
  split_ifs with hmem
  · rw [h _ (by intro k hk; exact mem_erase.mpr ⟨fun e=>hi (e ▸ hk),ht hk⟩)]
  · rfl

theorem actualPortCouplAboveAgree432(s:Finset n)(C:Op n)
    (hc:∀i j,i∈s∨j∈s→C i j=0)(x y:Wave n)(h:actualPortAboveAgree432 s x y):
    actualPortAboveAgree432 s (acts (coupl C) x) (acts (coupl C) y):=by
  intro t ht
  unfold coupl squareP
  simp only [act_smul,act_sum,WithLp.ofLp_smul,Pi.smul_apply,WithLp.ofLp_sum,Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases his:i∈s
  · simp [hc i j (Or.inl his)]
  · by_cases hjs:j∈s
    · simp [hc i j (Or.inr hjs)]
    · rw [act_mul,act_mul]
      congr 1
      exact actualPortPutAboveAgree432 s i his _ _ (actualPortPutAboveAgree432 s j hjs x y h) t ht

theorem actualPortCouplPowAboveAgree432(s:Finset n)(C:Op n)
    (hc:∀i j,i∈s∨j∈s→C i j=0)(x y:Wave n)(h:actualPortAboveAgree432 s x y)(k:ℕ):
    actualPortAboveAgree432 s (acts (coupl C^k) x) (acts (coupl C^k) y):=by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ',act_mul,act_mul]; exact actualPortCouplAboveAgree432 s C hc _ _ ih

/-- The finite pair polynomial as an operator, acting on an arbitrary wave. -/
def actualPortPairPolyOperator432(C:Op n):FC n:=∑ k∈range (Fintype.card n+1),((k.factorial:ℂ)⁻¹)•coupl C^k

theorem actualPortPairPolyAboveAgree432(s:Finset n)(C:Op n)
    (hc:∀i j,i∈s∨j∈s→C i j=0)(x y:Wave n)(h:actualPortAboveAgree432 s x y):
    actualPortAboveAgree432 s (acts (actualPortPairPolyOperator432 C) x) (acts (actualPortPairPolyOperator432 C) y):=by
  intro t ht
  unfold actualPortPairPolyOperator432
  simp only [act_sum,WithLp.ofLp_sum,Finset.sum_apply,act_smul,WithLp.ofLp_smul,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [actualPortCouplPowAboveAgree432 s C hc x y h k t ht]

theorem actualPortComplementTopFilled432(P C L:Op n)(hP:IsStarProjection P)(s:Finset n)
    (hr:P.trace=(s.card:ℂ))(hL:∀i j,i∈s∨j∈s→L i j=0):
    (acts (actualPortPairPolyOperator432 L) (pairWave (P*C*Pᵀ))).ofLp univ=
      (acts (actualPortPairPolyOperator432 L) (filled P C)).ofLp univ:=by
  apply actualPortPairPolyAboveAgree432 s L hL _ _ _ univ (subset_univ s)
  intro t ht
  exact (actualPortPairWaveProjectionTop432 P C hP s.card hr (card_le_univ _) t (card_le_card ht)).symm
end
end Paper
#print axioms Paper.actualPortPutAboveAgree432
#print axioms Paper.actualPortPairPolyAboveAgree432
#print axioms Paper.actualPortComplementTopFilled432
