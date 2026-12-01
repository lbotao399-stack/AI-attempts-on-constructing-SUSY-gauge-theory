# First unrestricted common-coupling Taylor coefficient of the original curvature remainder

Independent BV/QME lane, original Wilson–Majorana definitions.
This sums *all* sectors in the first nonzero common-\(\beta\)
coefficient of the highest transported-curvature mass coefficient.
It uses the full original compact gauge law, not a pin or a
single selected Taylor monomial. No extrapolation to the prescribed
positive coupling or negative mass, or score increment, is claimed.

Use \(M=m+4,\ p_0=6N^4,\ t=N/3,\ u=t-1,\ 3\mid N,\ N\ge36\).
The [companion full remainder recurrence][tubes] gives, in the
original common gauge action strength and complete Pfaffian convention,
\[
[M^{\,2p_0-2t}]\widehat I
=4\{B(u)[E(t)-E(u)]+E(u)[B(t)-B(u)]\},                 \tag{1}
\]
where \(E(l),B(l)\) are the [original integrated complete
electric/magnetic straight-line clover coefficients][anchor].
The products in (1) follow the original two independent histories,
and the disjoint original EOM contact has already been handled
by polynomiality. The vacuum Pfaffian's highest mass coefficient
is one; no Pfaffian probability or background inverse was used to
alter the original finite-mass law.

## 1. Minimum transfer order is four in the charged sector

Use the full one-time-slice neutral and origin-adjoint Haar
spaces \(H_0,H_{\rm ad}\) of the [inherited transfer theorem][anchor],
with \(K\) the product original single-edge temporal convolution,
\(v=e^{\beta V}\) the spatial Wilson density,
\(V=\sum_{P\ {\rm spatial}}(q_P-1)\), \(M_{\rm sp}=v^{1/2}\),
and \(T=M_{\rm sp} K M_{\rm sp}\).
For Peter–Weyl labels \(l_e=2j_e\) on all spatial edges,
one link's \(\lambda_{l_e}\) has first power \(\beta^{l_e}\);
\(\lambda_0=1+O(\beta)\) and
\(\lambda_1=\beta/4+O(\beta^2)\), by equation (21) of the
original transfer theorem.

A nonconstant neutral tensor, or any origin-adjoint tensor,
has a nonempty graph of active spatial edges \(l_e>0\).
At each vertex other than the origin in \(H_{\rm ad}\)
(and at every vertex in \(H_0\)), exactly one active edge
cannot give a gauge-invariant contraction. In \(H_{\rm ad}\)
the zero-edge tensor is also impossible because the external
origin spin has dimension three and no invariant. Any
nonempty finite forest has a component with at least two
leaves; hence an allowed nontrivial graph contains a cycle.
On the spatial periodic lattice of the stated sizes its
length is at least four. Thus \(\sum_e l_e\ge4\).
Equality requires four fundamental edges on an elementary
plaquette, since a simple four-cycle cannot wind around a
direction of size \(N\ge36\). Let \(P_{\rm ad}\) denote
the full orthogonal projection onto these minimal charged
tensors. Write \(\Pi_0\) for the orthogonal projection onto
constants in \(H_0\), and \(\kappa_0(\beta)\) for the
product constant eigenvalue. Thus, as formal expansions,
\[
K_0=\kappa_0(\beta)\Pi_0+O(\beta^4),\qquad
K_{\rm ad}=\frac{\beta^4}{4^4}P_{\rm ad}+O(\beta^5),\qquad
T_{\rm ad}=\frac{\beta^4}{4^4}P_{\rm ad}+O(\beta^5).
\tag{2}
\]
The norm statement needed below is only coefficientwise:
at each order the convolution coefficients have finite
rank (product kernels polynomial in finitely many links),
and \(M_{\rm sp}\) has polynomial multiplication coefficients.
Finite compositions, based link differentiation of these
smooth finite-rank coefficients, and traces are legitimate.
Equivalently, the original compact multiple integrals allow
Taylor differentiation at each finite order. The one explicit
\(1/\beta\) in the electric mark is removable in the expansion
shown next. No particle spectrum at physical positive \(\beta\)
is truncated.

## 2. All four clover leaves at the first common order

The original complete marked kernels from equations (18)–(20)
are
\[
J_{ij}=M_{\rm sp}K(vF_{ij})KM_{\rm sp},\qquad
J_{0i}=\beta^{-1}M_{\rm sp}K\{D_i,v\}KM_{\rm sp}.
\]
Each is a neutral-to-adjoint map, with the corresponding
restrictions of \(K\), and the trace formula for the complete
unrestricted two-point gauge coefficients is
\[
 B(l)=\sum_{i<j}\operatorname{Tr}_0
       \bigl(T_0^{N-l-2}J_{ij}^\dagger T_{\rm ad}^{l-2}J_{ij}\bigr),
\quad
 -E(l)=\sum_i\operatorname{Tr}_0
       \bigl(T_0^{N-l-2}J_{0i}^\dagger T_{\rm ad}^{l-2}J_{0i}\bigr).
\tag{3}
\]
The minus sign is the original electric time-reflection sign.
Both sides are pure-gauge coefficient integrals without
partition division. Use \(l\in\{u,t\}\), for which the
trace's neutral power is positive and has leading projection
\(\Pi_0\).

The magnetic kernel has leading term \(\beta^4 4^{-4}\)
times the map \(1\mapsto F_{ij}\) from constants, since
\(F_{ij}\) is already an origin-adjoint sum of complete
four fundamental plaquette leaves. For the electric kernel,
\(K_0M_{\rm sp}\) has a constant-valued part and a part
of order \(\beta^4\). The derivative \(D_i\) annihilates
constants, whereas \(\{D_i,v\}1=D_iv=\beta D_iV+O(\beta^2)\).
The nonconstant part of \(K_0M_{\rm sp}\) cannot contribute
at the resulting leading order (2). Hence the first
electric mark also has order \(\beta^4 4^{-4}\), now the
map \(1\mapsto D_iV\). Each term of \(D_iV\) is a marked
fundamental spatial plaquette at the origin; this vector
is gauge adjoint there by the inherited based-derivative
transformation law. Thus \(P_{\rm ad}D_iV=D_iV\).
No derivative of \(v\) or incoming link is discarded.

For \(U=qI+\sum_{a=1}^3 v_a e_a\), \(e_a=-i\sigma_a\),
four-leaf clover normalization gives each \(F\) leaf
the vector \(v_a/2\). Its squared color norm has independent
Haar integral \(3/16\), since the product around one
elementary plaquette is Haar. Different spatial plaquette
leaves are orthogonal as vector-valued functions: one leaf
alone has an edge not shared with the other, linear in its
fundamental variable and hence mean zero. Therefore the
sum of the three magnetic plane norms (four leaves per
plane) is \(12\cdot3/16=9/4\).

For fixed spatial direction \(i\), the original \(D_i\)
uses its outgoing left derivative and incoming right
derivative at the origin. The spatial action sum \(V\)
has eight distinct incident plaquettes contributing:
four around each link (the two other spatial axes and
their signs). Each derivative of a normalized trace
gives the based vector \(\pm v_a/2\), using
\(T_a=e_a/2\) in the actual derivative. The sign depends
on the link occurrence, but distinct plaquettes remain
Haar orthogonal. The sum over the three directions is
thus \(24\cdot3/16=9/2\). This gives the entire complete
source coefficients, not a lower bound from one selected
spin component.

Insert these kernels and (2) in the full trace (3):
\[
 B(l)=\tfrac94\,4^{-4l}\beta^{4l}+O(\beta^{4l+1}),\qquad
 E(l)=-\tfrac92\,4^{-4l}\beta^{4l}+O(\beta^{4l+1}).
\tag{4}
\]
Here each mark supplies four powers and each intermediate
charged transfer factor supplies four, so no lower common
coupling order survives. The full Haar expression at a
nonzero original coupling is unchanged.

## 3. Entire first nonzero common order of the signed remainder

Since \(t=u+1\), the two terms of (1) involving \(B(t)\)
or \(E(t)\) start at \(\beta^{8u+4}\). The equal-separation
two-history part of (1) therefore gives exactly
\[
\boxed{[\beta^{8u} M^{12N^4-2t}]\widehat I
=81\,4^{-8u}>0.}
\]
At \(N=36\) this is \(81/2^{176}\). The common variable is
already identical in both independently integrated histories:
this coefficient includes every spatial face and color choice,
all orientations, and excludes all lower common Taylor powers
at that mass degree. It is stronger than identifying a
nonzero multivariate sub-sector. The coefficient cannot
be used as a negative endpoint sign at prescribed
\(\beta=4\log N\) and \(m=-1/2592\). At those parameters
the other mass and coupling terms must still be controlled,
and \(I\) is not \(P\) by itself. No rubric change is suggested.

[anchor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/absolute_original_determinant_anchor.md
[tubes]: CONNECTED_UNRESTRICTED_REMAINDER_TUBES.md
