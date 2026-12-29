# Original Tails variable analytic radius: optimal local quadratic tolerance in this bound

Research quantitative refinement of packet139 on original #1591 Tails.
No new analytic assumptions except the same original Local/Connected
uniform label count and arbitrary finite bounded Borel stencil.
No proof of higher moment at smaller cells or general D01 gate.

The original Tails §§2–4 proof takes R=u^(5/2) as particular radii,
but its recurrences (4)-(5) use arbitrary R before substituting that
choice: initial total R, initial root R/u^4, per-root max
Q R u^(-14/5) by min(u^-4 m^(6/5),m^-14/5), nonlinear total
Q³ R² u^-4 m^(-8/5). The same induction and geometric sums work
for ANY positive R=R_N with

  Q R u^(-14/5) times every fixed single-step cost→0,
  Q R m_t^(-14/5)→0.                                    (1)

Keep exact square-zero radii R/(2n) and complete paired line radii
as in Tails §3; their extra contribution remains uniformly bounded.
After original mean centering/Restoration, coefficient upper
C exp(C Q³ R²/u⁴) replaces exp(C Q³ u). No other change of variable
count or source. Thus for shrinking tolerance δ_N and
n=floor(δ_N R/8)≥1, the extracted moment/Markov yields

  original [1_failure ||T_I||] ≤ P_N
             exp(C Q³ R²/u⁴ − c δ_N R),                  (2)

where fixed retained t,d and raw list; need δ_N R→∞ and
Q³ R²/u⁴=o(δ_N R). To union over up to M^C centers/coordinates
and original finite sharp prefactors require δ_N R≫ y=log M times
constant. These are quantitative sufficient conditions in this
same proof, not a stronger unproved generic concentration theorem.

For actual bounded p² average δ_N~g²~y^-1, choose cell u=y^γ
with any fixed γ>3/4, and let R=y^r with

                  2 < r < min(14γ/5, 4γ−1).

The interval nonempty precisely for γ>3/4 (the 14γ/5 bound
already >2 there). Strict power margins absorb all Q=y^o(1)
and fixed step costs. Then δ_N R=y^(r−1)≫y and (1)-(2)
are satisfied; m_t comparable M at fixed output absorbs R.
Hence packet139's true full source global-over-cells quadratic
upper moment is available already at u=y^(3/4+ε) for any
fixed ε>0. The local rank-one wave exclusion of 139 carries
over with this smaller energy cell (packet139 filtered small
cell u_f=y^.45 unchanged), still requiring local diffuse cap
P/V_cell with ε_density<.2, or broad localized ball R_ball≥u
with R_ball≫g^-1. Distinguish analytic radius R from physical
shape radius R_ball.

For δ_N~g⁴~y^-2 a similar test requires r>3 and r<4γ−2,
hence γ>5/4 already from nonlinear cost; this is not a payment
of the desired quartic at the original small cells. Even with
optimized radius, reduced local threshold γ>.75 still exceeds
#1592 microscopic localization regime γ'<.25.
No claimed source at smaller scales absent a different estimate.
No D01/U09 grade.
