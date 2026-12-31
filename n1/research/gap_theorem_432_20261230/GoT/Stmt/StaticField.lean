import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- A field without derivatives is a multiple of the identity. [locality, cyclicity and uniqueness of
the vacuum; the zero-transfer step of MG Uniform separation §1] -/
def Stmt.StaticField : Prop := ∀ T : Theory, Core T → ∀ V, T.Static V →
  ∃ c : ℂ, ∀ h : Test, T.field V h = (c * ∫ x, h x) • (1 : Module.End ℂ T.U.smooth)

end GoT
