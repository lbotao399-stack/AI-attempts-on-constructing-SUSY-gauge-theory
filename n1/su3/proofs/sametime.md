# One radius for the real rows, their adjoints and their products

OpenAI Codex, 2027-01-01. Additional F10 consequence of
[threshold (1)](threshold.md) on the representation of
[ground](ground.md). This result is downstream of E15.2.
The earlier charge construction, which supplies inputs to
threshold, uses [filter](filter.md) and [domains §2](domains.md)
independently of any positive spectral threshold.

## 1. A real smearing and a uniform estimate

Let $0<\sigma\le1$ be fixed. For every $R\ge1$ use
\[
 h_R(t,y)=T_R^{-1}\eta(t/T_R)\chi(y/R),\qquad
 R^\sigma\le T_R\le R .
\]
Both profiles are real smooth compact tests, $\int\eta=1$,
$\operatorname{supp}\eta\subset(-1/4,1/4)$ and $\chi=1$
on the unit spatial ball. They can range over bounded
sets in the corresponding test spaces with common compact
supports. Allow distinct profiles per row, pairing
conjugates with identical profiles when taking adjoints.
Write $D=1+H$. In the notation of [plateau §1](plateau.md)
let $X_R$ be a localized physical row, dotted or undotted,
and $X$ its global counterpart.

For each nonnegative integer $l$ and each $K>0$ one has
\[
 \|D^l X_R\Omega\|\le C_{l,K} R^{-K},\qquad
 \|D^l X_R\psi\|\le C_l R^3\|D^{l+2s}\psi\|,                       \tag{1}
\]
where $s$ is as in plateau (2). In fact parity kills
the invariant-line term. In the spectral integral of
filter §1 use $E\ge d>0$ off that line. For $L\ge j$
\[
 |\widehat\eta(T_RE)|\le C_L(1+T_RE)^{-L}
             \le C_{L,j,d}T_R^{-j}(1+E)^{-(L-j)} .
\]
Take $j>(K+3)/\sigma$ and $L-j$ large enough for the
fixed polynomial spectral bound with $D^{2l}$ inserted.
Spatial smearing costs at most $R^3\|\chi\|_1$ in norm.
This proves the first bound. The second follows from
energy (5) because each time derivative of the rescaled
test costs $T_R^{-1}\le1$ in the one-norm. It holds also
on every fixed linear combination with bounded coefficients.

For a fixed homogeneous compact local word $A$ inside
$|t|+|y|<b$, one has $R>2b+T_R/4$ eventually. Hence
plateau (3) and $X\Omega=0$ give
\[
 (X_R-X)A\Omega=(-1)^{|A|}A X_R\Omega .
\]
Each fixed $A$ has a power bound between graph norms.
Thus the same rapid decrease in every graph norm holds
for the difference on the local span. This applies also
to the literal adjoint restricted to smooth vectors.
Indeed the finite adjoint on that domain uses the
complex conjugate time test, which here is the original
one. The signs and the matrix $-S$ are exactly those
of plateau §1.

The same two estimates, with the corresponding limiting
generators in the last display, hold for the localized
$-\Theta_{44},i\Theta_{4j}$ and the improvements
$C^1_{4\nu},C^3_{4\nu}$ of [momentum](momentum.md)
with limits $H,P_j,0,0$. Use their zero vacuum values
there. Each improvement is a sum of spatial derivatives
in these components, so commutes with every fixed local
word eventually. For the stress commutator use the
identity of [real §3](real.md) separately at each $R$.
It applies throughout the displayed time support since
only the interior commutators enter it. For the boundary
terms in [surface](surface.md) the spatial derivative
kills any constant and local commutation has the same
margin. Thus their rapid decrease holds on the local
span too.

## 2. Simultaneous products

Take any fixed ordered word of the above operators and
their indicated formal adjoints, including interspersed
fixed compact smooth local fields and translation
generators. Let $W_R$ denote the word evaluated with
the **same** $R$ throughout, $W$ the corresponding
global word. For every $\psi\in\mathcal D_{\rm loc}$,
\[
            \|D^l(W_R-W)\psi\|\le C_{l,K,W,\psi}R^{-K}.             \tag{2}
\]
To see this telescope with a localized prefix and
a global suffix. The suffix applied to $\psi$ is a
fixed local vector by domains §2. Bound the one
difference on that vector by §1 at the graph order
needed for the prefix. By (1) and the fixed graph
estimates that prefix costs at most $C R^{3m}$ for
a word of length $m$. Use $K+3m$ on the difference
and sum. This argument requires no estimate of
a plateau commutator on a second observable growing
at the same rate.

In particular let $T_{\alpha,R}=X_{\alpha,R}$ and
take its actual adjoint on the common smooth domain.
With $P_{\nu,R}$ denoting the stress integrals in
the stated units, $P_{0,R}$ the energy integral,
\[
 \begin{split}
 \{T_{\alpha,R},T_{\beta,R}^*\}
       -2(\delta_{\alpha\beta}P_{0,R}
                   +(\sigma_j)_{\alpha\beta}P_{j,R})&\longrightarrow0,\\
 \{T_{\alpha,R},T_{\beta,R}\}&\longrightarrow0 .
 \end{split}
\]
Both limits have (2) on the local span by [brackets](brackets.md).
The result covers each of the four real combinations
and their squares. It also gives the rapid vacuum
estimate for each at the common radius without using
two distinct smearing conventions for a pair of adjoints.

## 3. A bounded realization

An optional realization on the entire Hilbert space
uses $B_R=e^{-u_RH}$, $u_R=e^{-R}$, on both sides
of each localized charge or stress. Each $B_R X_R B_R$
is bounded by (1) and spectral calculus. The adjoint
of this bounded operator is the sandwich of the
partner, since both inner products are evaluated on
heat ranges. The Hermitian combinations are bounded
self-adjoint operators. On smooth vectors
\[
 \|D^l(B_R X_R B_R-X_R)\psi\|
       \le C_l R^3 u_R\|D^{l+2s+1}\psi\| .
\]
Insert $B_R-1$ once on each side and use
$1-e^{-u_RE}\le u_RE$. The sandwiches have the same
second bound in (1) uniformly in $u_R$, so (2)
still holds by the same telescope. For any Hermitian
row combination the bounded operators converge in
strong resolvent sense to its self-adjoint closure.
Indeed the resolvent difference applied to
$(T-z)\psi$ on the common core is bounded by
$|\Im z|^{-1}\|(T_R-T)\psi\|$, with $T_R$ here
the bounded combination. The range of these tests
is dense by domains §1.

The local integral without the heat factors gives
the domain statements in §§1–2. The bounded realization
is an additional operator limit. None of these estimates
implies strong convergence with a fixed real time width
or supplies the common threshold used in (1).
