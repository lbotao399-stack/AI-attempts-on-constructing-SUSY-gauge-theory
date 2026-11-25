# Stress-trace coefficient from unselected Wilson measurements

Fix the October SU(2) family, extraction order, final table, and hierarchy in
`OctoberRecovery.su2_funded_observables`. The SAME final table supplies the
all-viewer OPE estimates: `OctoberEndpoints.lean:35–44` packages the core
from `analytic_at_order` into the accepted witness; `YM/Independent/Core.lean:18–23`
gives its services. Write $C_v(a,b;r)$ for the correlation of $a,b$ at
$x_0=-re_{\mathrm{time}}/2$, $x_1=re_{\mathrm{time}}/2$ in viewer $v$.
The choice $v=\mathrm{none}$ is the unselected Wilson hierarchy, and $s$ denotes
its designated character. For $r>0$, the enclosing ball about $x_1$ has radius
$r$ and $\lVert x_0-x_1\rVert=r$, so the OPE room has $M=\eta=1$.

For any fixed quotient field $a$ of grade four, take the same representative twice.
Its total degree is $4+4=8$. The zero-grade OPE term is independent of the viewer.
Each of the two remainders at exponent loss $1/2$ is bounded by $r^{1-8-1/2}$.
Uniformly in $v,w$, for sufficiently small positive $r$,

$$
\lvert C_v(a,a;r)-C_w(a,a;r)\rvert\le 2r^{-15/2}.
$$

Here `YM/Trace2/Transfer.lean:112–127` supplies the estimate and
`YM/OPE/Eye/Word.lean:45` identifies the named representative reading.
For $W(r)=r^8\log^2(r^{-1})$ the error is bounded by
$2r^{1/2}\log^2(r^{-1})\to0$, as checked in `YM.Trace.log_weight_rate 0`.

Let $\tau$ be the exact stress trace on this table and
$m_v=\langle\tau\rangle_v$. The field in the public published limit is
$a=\tau-m_s\mathbf1$. The selected short-distance limit is
$3\dim_{\mathbb R}\mathfrak{su}(2)/\pi^4$, and
`SU2Dimension.lean:76–116` gives $\dim_{\mathbb R}\mathfrak{su}(2)=3$.
Thus

$$
\lim_{r\downarrow0}W(r)C_{\mathrm{none}}(a,a;r)
=\lim_{r\downarrow0}W(r)C_s(a,a;r)=\frac9{\pi^4}.
$$

Translation invariance and unit normalization give
$C_v(\tau-e\mathbf1,\tau-e\mathbf1;r)
=C_v(\tau,\tau;r)-2em_v+e^2$ by `YM.Trace.centered_formula`.
Consequently,

$$
C_v(\tau-m_s\mathbf1,\tau-m_s\mathbf1;r)
-C_v(\tau-m_v\mathbf1,\tau-m_v\mathbf1;r)=(m_v-m_s)^2.
$$

The source bound $|m_v|\le\mathrm{cape}(F)$ gives
$(m_v-m_s)^2\le4\,\mathrm{cape}(F)^2$ uniformly. Since $W(r)\to0$,
the same coefficient holds for each viewer's own connected two-point
function, including a viewer chosen separately at each radius.

For positive $r_j\to0$ and arbitrary prescribed positive support radii $d_j$,
apply `OctoberRecovery.weighted_lattice_probes` to the two trace fields, the
above time pair at $r_j$, and complex weights $W(r_j)$. It supplies representatives
$v_j$, nonnegative real smooth tests $t_j$ of integral one supported in the
$d_j$-ball about the pair and off coincidence, and strictly increasing $q,N$.
For every mesh sequence $M$ eventually satisfying $M_j\ge N_j$,

$$
\lim_{j\to\infty}W(r_j)
\,\mathrm{smear}_{M_j,\,p(q_j)}(v_j,t_j)=\frac9{\pi^4}.
$$

Here $p$ is the extraction sequence of the same hierarchy. In particular
$d_j=r_j/8$ restricts the relative separation to the prescribed scale.
The statement concerns smeared measurements with mesh and volume taken along
the displayed thresholds.

[Six verified phase and finite-lattice identities](OctoberUnselectedTraceTransfer.lean) · [Lean receipt](unselected_trace_replay.json)
