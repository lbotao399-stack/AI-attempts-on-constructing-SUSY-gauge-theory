# Moving a local operator through one Wilson half step on a cylinder

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at B08.5, D02, B09 and D10. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **4bb467e6556d77bee45a4892f8b6db79bfe1d170**.

## 1. Two physical cuts

Use [signed pressure §§2–4](wilson_signed_pressure_dec12.md) and
[the balanced rows (1)](wilson_joint_odd_blocks_dec14.md) on a
rectangular torus. Take a fixed time period $M\ge8$, two fixed
spatial periods at least eight and one spatial length $L_1\to\infty$.
Take $\beta\ge4$ finite and real $m>-1$, periodic spatial spin and
links, antiperiodic temporal spin, negative Majorana exponent and
the original division by $\operatorname{Pf}(C)$. Write $Z_1>0$ for
the physical vacuum and $Z_2$ for the vacuum with just the long
axis additionally antiperiodic. For fixed transverse data,
$$
                 1\le Z_2/Z_1\le C .                                  \tag{1}
$$
The first inequality uses the long-axis positive transfer with
parity inserted for $Z_1$. The second is the single spatial seam
bound in signed pressure §4. The number of changed bonds is the
product of the three fixed periods. No smallness of $C-1$ is used.

Let $R$ be a finite tensor of static site representations and
$\mathcal H_R$ the singlets after adjoining it to the full spatial
gauge and canonical Fock space. Write $d_R$ for its dimension on
the static slots alone. On the unrestricted space let $K$ be the
temporal kinetic convolution, $v$ the magnetic multiplier and $L$
the factor in balanced rows §1 with $LL^\dagger=F_m^{\rm can}$.
Put
$$
 V=K^{1/2},\qquad W=v^{1/2}L,\qquad
 G_R=W^\dagger V\big|_{\mathcal H_R},\qquad T_R=G_R^\dagger G_R .
$$
Tensor identities on every static slot are understood. Spatial
multiplication and the kinetic convolution commute with the joint
site action. The spatial Fock frame is the one in balanced rows,
unitarily equivalent to the positive square root frame. For
$p=2M$, use Schatten $p$ norm on one half step. Then
$$
 \|G_R\|_p^p=\operatorname{Tr}_{\mathcal H_R} T_R^M
                     \le d_R Z_2 .                                  \tag{2}
$$
Indeed [the character formula §1](wilson_twist_charge_dec20.md)
inserts one character for each slot on its full temporal winding.
In long-axis transfer these are bounded multiplications of product
norm at most $d_R$, even for coincident slots. Apply trace Hölder
to the $L_1$ transfer powers, with parity of norm one. This uses
no positivity of the signed density at fixed links.

For a finite set $I$ of bonds write $P_j$ for the kinetic projection
on doubled label at most $j$ on every bond in $I$. Uniformly in
$L_1$ and in the locations, at fixed slot bounds,
$$
            \|G_R(1-P_j)\|_p\le C_I e^{-cj} Z_1^{1/p}.               \tag{3}
$$
Here are the domain checks for
[static multiplicity (2)](wilson_static_multiplicity_dec14.md).
Its tile proof of the one-bond bound keeps the static factors
unchanged in the common exterior representation. It needs only
a fixed cap on their total spin at any one vertex. For general
$R$ use that cap in $q_v\le2+D/2$ there, with $D$ the cap on
*doubled* spin. Both numerator and replacement preserve every
bond parity. Partition each of the three spatial circles into
intervals of two or three sites. Each tile still has at most
27 sites, at least three internal legs at each vertex, bounded
neighbor incidence and at most $(2r+1)^3$ tiles within $r$ steps
of a given tile. These are the geometry bounds in the growing
boundary test of [screening (24)–(29)](../wilson_physical_flux_current/screening.md).
Wrapping a shorter direction reduces this volume bound. An
exhausted boundary is empty. Thus the same high-label estimate
holds on these rectangles with exponent independent of $L_1$.
The two half-step frames have the same $G_R^\dagger G_R$.
Sum over bonds by a disjoint first-failure split, using (1),(2),
and increase the constant for bounded $j$.

## 2. Local operators and a change of Fock frame

Use finite sums of products of the following on finite sets of sites
and bonds, also with matrices on finitely many static slots:

* polynomial gauge multiplications, allowing conjugates,
* finite Peter–Weyl matrix units on a link,
* canonical creations and annihilations.

Reorder the products by the canonical signs. On each bond a product
involving a matrix unit is an integral operator with polynomial kernel
of two link variables. The others are multipliers. We use bounded
operators of a definite fermion parity intertwining the site actions
from one choice of slots $S$ to another $R$. A Haar average of the
conjugated map preserves this class, locality and parity since all
the appearing representations are finite. In what follows, a local
approximation can enlarge the support a finite amount determined by
its accuracy, independently of $L_1$ and of translations.

For $X=W$ or $W^\dagger$ and such a local map $A$, for every
$\eta>0$ there is a local intertwiner $B$ of its parity satisfying
on the full spaces
$$
 \|X^{-1}AX-B\|+\|A-X B X^{-1}\|<\eta .                              \tag{4}
$$
The same approximation works tensored with the identity on any
spectator slots. We give the proof since global bounds on $X^{-1}$
would depend on the length.

Take a kernel term from $U'$ to $U$ differing only on the finite
integrated bonds. It suffices to approximate
$$
        [X(U)^{-1} A(U,U') X(U)]\,[X(U)^{-1}X(U')]
$$
uniformly both as an operator on Fock space and after left
multiplication by $X(U)$ and right multiplication by $X(U')^{-1}$.
The integrated variables have probability Haar measure, so the
two kernel suprema dominate the operator norms by Cauchy–Schwarz.

First use the maximum of Fock operator norm and the norm after
conjugation by $X(U)$. This is submultiplicative. Conjugation in
either direction by $X$ acts on the linear creation and annihilation
space by a matrix of bounded norm independent of $L_1$. Indeed
$\Gamma(B_m^{-1/2})$ acts by the one-body matrix or its inverse
on the two types. The triangular exponential in balanced rows §1
adds the single linear commutator with its exponent, since the
second commutator vanishes. The same holds for the adjoints.
The only matrices needed are $A_{\rm can}$, its adjoint, the
powers $B_m^{\pm1/2}$, and transposes and products. They are
uniformly approximated in operator norm by fixed-range polynomials
in the shifts. For $B_m^{\pm1/2}$ expand about $(4+m)1$ with
ratio $3/(4+m)<1$. Each row of error of Euclidean norm $a$
costs at most $2a$ in Fock norm before conjugation, and $C a$
after it, by the canonical anticommutators. This proves the
approximation of the first factor in the maximum norm.

For the ratio interpolate the changed adjoint bonds by their linear
segments, using the transpose on reverse hops. The directional
shifts are contractions also along this auxiliary interpolation,
so the same one-body bounds hold. Interpolate the scalar $\log v$
linearly between its endpoint values. Its difference has a bounded
local polynomial expression from the incident spatial plaquettes.
Denote the interpolated factor by $X_s$ for $0\le s\le1$. Its
right logarithmic coefficient $X_s^{-1}\partial_s X_s$ is a scalar
plus a quadratic Fock polynomial, uniformly approximable in the same
maximum norm by local polynomials. In detail:

* The determinant contributes
  $\frac12\operatorname{tr}(B_m^{-1}\partial_s B_m)$.
  The variation of $B_m$ has fixed support and bounded trace norm.
* For $D=B_m^{-1/2}$ the exterior factor contributes
  $d\Gamma(D^{-1}\partial_s D)$, with $d\Gamma$ the derivative of
  exterior multiplication by a one-body change of basis. On each
  wedge it acts on one slot at a time, hence in Fock coordinates
  it is the creation–annihilation quadratic with that matrix.
  In the differentiated series for $D$, degree $k$ costs at most
  $C k [3/(4+m)]^{k-1}$ in trace norm, by keeping the one changed
  factor in trace norm. The same expansion without a derivative
  approximates $D^{-1}$ in operator norm. Each term containing a
  changed bond has both ends in a fixed enlargement at fixed degree.
* The pairing exponential contributes its differentiated exponent.
  Conjugate each contribution by the factors to its right in $X_s$.
  On the linear generators these have the bounded one-body actions
  just computed, uniformly approximable by the same series.
  A quadratic with trace-class coefficient is bounded by a constant
  times its trace norm in both norms, by expanding into singular
  row pairs before applying the bounded linear substitutions.
  This also handles the reversed factor order in $W^\dagger$.

Thus the coefficient has bounded maximum norm. Solve
$\partial_s(X_0^{-1}X_s)=(X_0^{-1}X_s)(X_s^{-1}\partial_s X_s)$
by ordered integration. With bound $C$ the term of order $k$ has
norm at most $C^k/k!$. Truncation and the preceding finite
approximations give local polynomial kernels to arbitrary accuracy,
including the dependence on the two endpoint link lists.
Integrals of the finitely many scalar coefficients in $s$ are
constants. Reversal also bounds $X(U)X(U')^{-1}$ in ordinary
norm, by conjugating the inverse ordered evolution by $X(U)$.
Consequently the error after conjugation by $X(U)$ still has
arbitrarily small norm when multiplied by $X(U)X(U')^{-1}$ on
the right. This proves both assertions in (4). Average over site
actions if necessary. Equivariance of $X$ preserves both errors.

## 3. Passage in either direction

Let $H_R$ denote $G_R$ or $G_R^\dagger$ with both sectors using
the same choice. For every local $A:S\to R$ as above and every
$\eta>0$ there is a bounded local intertwiner $A':S\to R$ of the
same parity, with
$$
 \boxed{\displaystyle
            \|A H_S-H_R A'\|_p\le\eta Z_1^{1/p}.}                  \tag{5}
$$
Its coefficients and finite support can be chosen independently
of all sufficiently large $L_1$. One may impose a fixed bound on
the number and dimensions of arbitrary additional spectator slots.

For $H_S=G_S$ choose $B$ by (4) with $X=W^\dagger$, to accuracy
$\epsilon$. Replacing $A G_S$ by $W^\dagger B V$ on singlets
costs at most $\epsilon\|G_S\|_p$. Take $I$ containing the
gauge support of $B$ and put
$$
                           A'=V^{-1} B P_j V .
$$
Only the bonds of $I$ enter. The other convolutions cancel and
the projected input and polynomial outputs have bounded harmonic
support on $I$. At fixed $\beta>0$ every convolution eigenvalue
there is strictly positive. Hence this expression is a bounded
finite matrix on those links. Since $P_j$ commutes with $V$, the
omitted term on the input is
$$
                [W^\dagger B(W^\dagger)^{-1}]G_S(1-P_j) .
$$
Its norm is at most $(\|A\|+\epsilon)\|G_S(1-P_j)\|_p$ by (4). Choose $\epsilon$ first and
$j$ second using (1)–(3).

For $H_S=G_S^\dagger$ project first on its kinetic output, on
the gauge support of $A$. The cost is at most
$\|A\|\|G_S(1-P_j)\|_p$. Now $B=V^{-1}A P_j V$ is bounded
local by the same argument, and
$$
                 A P_j G_S^\dagger=G_R^\dagger(W^{-1}B W).
$$
Use (4) with $X=W$ to approximate the last factor in ordinary
norm, with error multiplied only by $\|G_R\|_p$. This proves
(5). In both constructions the approximant acts trivially on
spectators since it can be formed before restriction. No inverse
of the full time transfer was applied to a general state.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
