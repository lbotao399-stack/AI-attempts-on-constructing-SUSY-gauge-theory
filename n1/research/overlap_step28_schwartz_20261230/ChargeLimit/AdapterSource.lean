import ChargeLimit.AdapterGenerator

/-! Isolate the gauge-density term in the literal oriented source. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

open Equation (kernel force source average linkRow)

/-- The coefficient with all fermion derivatives removed. Keep the
turn field at the same side of the source in both conventions. -/
def original (r : Bool) (w : Weight N) (x : Lattice N) (α : Fin 4) : Mark N :=
  fun U => ∑ i, ∑ a, (logSlope r w (coarse r x i) a U : ℂ) • turnField x α i a

/-- Exactly the part of this source coming from the variation of the
fermion form, with its sign and original product order. -/
def quadratic (r : Bool) (x : Lattice N) (α : Fin 4) : Mark N :=
  fun U => ∑ i, ∑ a, Clover.ori r •
    (-form (kernel r (opposite N) (coarse r x i) a U) * turnField x α i a)

theorem split (r : Bool) (cut : Lattice N) (w : Weight N) (e : Edge N)
    (a : Fin 3) (U : GaugeField (N*2)) (Y : Grassmann N) :
    Clover.ori r • (-force r cut w e a U * Y) -
    Clover.ori r • (-form (kernel r cut e a U) * Y) =
    (2:ℂ) • ((logSlope r w e a U : ℂ) • Y) := by
  rw [← smul_sub,← sub_mul,force,neg_add,add_sub_cancel_right,← neg_smul,
    smul_mul_assoc,one_mul,smul_smul,signed,mul_smul]

theorem oriented (r : Bool) (β : ℝ) (hc : IsCutoff c) (x : Lattice N)
    (α : Fin 4) (U : GaugeField (N*2)) :
    source r β hc x α U - quadratic r x α U =
      (2:ℂ) • original r (wilsonFamily N β hc) x α U := by
  simp only [source,quadratic,original,← Finset.sum_sub_distrib,Finset.smul_sum,split]

def correction (x : Lattice N) (α : Fin 4) :=
  average (quadratic false x α) (quadratic true x α)

def schedule (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4) : Mark N :=
  fun U => (4/(β:ℂ):ℂ) • average
    (original false (wilsonFamily N β hc) x α)
    (original true (wilsonFamily N β hc) x α) U

/-- Divide the literal response by β/4. The generator conversion
and the minus on the source combine into a positive factor two. -/
theorem normalized (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) :
    (4/(β:ℂ):ℂ) • (linkRow β hc x α U - correction x α U) =
      (2:ℂ) • schedule β hc x α U := by
  rw [linkRow,correction,average,average,← smul_sub,add_sub_add_comm,
    oriented,oriented,← smul_add,smul_comm (1/2:ℂ) (2:ℂ),smul_comm _ (2:ℂ)]
  rfl

end ChargeLimit.Adapter
