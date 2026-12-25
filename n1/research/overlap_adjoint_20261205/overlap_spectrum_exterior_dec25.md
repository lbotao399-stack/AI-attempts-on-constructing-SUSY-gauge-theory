# A spectral list on every centered exterior power

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Continue [local (1)–(6)](overlap_spectrum_local_dec25.md),
blob **af006d4f00404d74786b2e850dc0c08e95e4c1a1**,
at **e1f352893de88098373a21a3aa7d067e5eb06085**.
Use [words (1)–(5)](overlap_occupied_words_dec24.md),
blob **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**,
[variation (1)](overlap_division_variation_dec24.md),
blob **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**,
and [connected (1)–(3)](overlap_division_connected_dec24.md),
blob **410a60374454c009fc491f795d845805283f7f17**.
The gauge law, positive vacuum $\mathcal Z$ and auxiliary
parameters are those of local, with zero bare mass.
Write $y=x_N$. The bounds below allow a fixed polynomial
$Q=C(1+y)^C$, chosen sufficiently large for the fixed
stencil envelopes. It will be independent of the
number of rows and spectral marks.

## 1. Partial exterior norm

At one gauge field take the centered coefficient
$T(f,g)$ of words (2) on $p$ rows $f_i$ of one
chirality $\sigma$ and $q$ rows $g_j$ of the other,
in that order. Use the original permutation to
return to any given order. Denote the kernel
dimensions on those two spaces by $r_\sigma$
and $r_{-\sigma}$. All $r_\sigma+r_{-\sigma}$
zero slots are compulsory. Unless
$$
            p-r_\sigma=q-r_{-\sigma}=k\ge0,                         \tag{1}
$$
the coefficient is zero. Otherwise mark each
of the $k$ centered cross contractions by its
actual singular value of $D$, retaining their
**common unordered list** with multiplicities.
The value zero is marked once per compulsory
kernel pair, of either chirality. One can retain
the two kernel dimensions separately.
Define $|T(f,g)|_{\rm var}$ as the sum of
absolute coefficients over these lists.
This includes any coarsening into bands.

Here is a precise construction. In words §2 use
paired unitary bases, including every matching
and mismatching pair. At positive height $c<1$
there are two individual matches between opposite
slots in the displayed $J$ block, each with its
own sign. The ratio on one match has modulus
$\sqrt{1-c^2}/c$. Use that block's actual
coefficient $c^2$, $c\sqrt{1-c^2}\,J$ or
$-(1-c^2)$ according to whether zero, one or
two matches occur. Weight each match with the
same indeterminate for its height. At $c=1$
the centered coefficient has only the empty
choice. At zero use the compulsory top
coefficient of the mismatching line with the
sign in words §2. Thus the coefficient is a
polynomial, without division on zero strata.
It is independent of the choice of paired
bases in a degenerate space. Equivalently
apply the spectral multiplier to the first
chirality of rows on the positive subspace
only, multiply by the known formal weight for
the kernel, and collect equal monomials. Each
term uses exactly one slot of that chirality
per positive match. Independent changes of
phase on separate Wick pairings **before**
antisymmetrization need not have this property.

For an orthonormal coordinate system on
chirality $-\sigma$ and an increasing subset
$E$ of size $q$, let $e_E$ be its row list.
Then, pointwise,
$$
 \boxed{\displaystyle
   |T(f,g)|_{\rm var}
       \le \left(\sum_{\substack{E,\ |E|=q\\
                                 \mathrm{coordinate\ subsets}}}
                       |T(f,e_E)|^2\right)^{1/2}
                            \prod_{j=1}^q\|g_j\| .}                 \tag{2}
$$
Indeed the displayed square sum is unchanged
under every unitary change of the opposite basis,
by the induced exterior unitary. Use the basis
above. Each nonzero $T(f,e_E)$ then has **one**
list. The required zero coordinates are included,
and every remaining opposite coordinate forces
its own positive height. In the expansion
by multilinearity the multiplier of $T(f,e_E)$
is the minor of the $g$ rows on $E$. Take
absolute values before grouping the lists.
Cauchy–Schwarz, Cauchy–Binet and the Gram
bound prove (2). In particular (2) holds
also if $p<q$, if $q=0$, or when the original
Pfaffian vanishes. Exchanging the two chiralities
gives the same marking.

A further use of Cauchy–Binet on the first
rows bounds (2) by the Hilbert norm of the
full centered coefficient of bidegree $(p,q)$
on coordinate subsets, times both products
of row norms. This observation will also be
used for rows with completely arbitrary gauge
dependence.

## 2. The weighted square

Choose any $l$ of the $p$ rows to be the
local singlets $f_i$ of local §1, **before**
their physical $a^{1/2}$. Their per-site size
is bounded by $a^2 C(1+y)^C$. Move them first,
accounting for the permutation, and write
$j=p-l$. Include a copy of each of these
$l$ lines with its partner, and all coordinate
lines of both chiralities. In variation (1)
give the local rows and the coordinate rows
the respective **row** multipliers
$$
        \alpha=\frac1{a Q(1+l)},\qquad \gamma=\frac aQ .
$$
The corresponding strengths there are their
squares. Redundant rows are allowed by the
dilation in [square §3](overlap_division_square_dec24.md).
Let $v$ be the resulting coefficient vector
including every subset. Then
$$
          \frac1{\mathcal Z}\int\|v\|\,d\mu
                                    \le e^{C_0 V_0}.               \tag{3}
$$
The constant can use the vacuum deficit at
the given period. There is no microscopic
volume in its exponent. The norm is taken
before every gauge integration.

To prove (3) use the nonnegative square root
on the right of variation (1). The coordinate
part of this linear evaluation inserts exactly
$$
    \exp\left(\gamma^2\!
           \sum_{\substack{x,\nu=\pm1\\
                          \mathrm{sites,\ chiralities}}}F_{x,\nu}
         \right)
$$
on the left of the original density, with the
signed color sums of [sites §1](overlap_division_sites_dec24.md).
For the local part retain each of the $2l$
odd directions separately with multiplier
$\alpha$. Select both or neither on each line
and restore the sign $\sigma$ per selected
line and the left-source permutation. The
absolute coefficient sum bounds this selection.
At a fixed site the two even coordinate
directions can be evaluated by the exponential
or by commuting copies, since their individual
powers above three vanish. For instance split
each direction into $M$ distinct commuting
square-zero copies of weight $1/M$, sum their
ordered subset coefficients and let $M$ tend
to infinity. At any fixed lattice the limit
has the stated factorials. All estimates below
are independent of $M$.

Assign weight one in **degree** to an odd
direction and two to an even coordinate
direction. For a term of weighted degree $b$
after $r$ steps increase its coefficient norm
by the factor $\rho_r^b$ where
$$
                       \rho_r=a^{-1}L^{-3r/5}.
$$
In particular $\rho_r\ge n_0 L^{2N/5}\ge1$.
By local (1) at $r=1$ the total increased
per-anchor cost in the increments and newly
extracted scalars is at most $1/Q_0$, with
$Q_0=C(1+y)^C$ sufficiently large and $Q$
chosen afterwards. Indeed each odd root cost
before the increase is at most
$a C(1+y)^C/[Q(1+l)]$ and each even one
costs $C a^2/Q^2$ in the sum over its copies.
There are only $2l$ odd choices. The per-hit
sum after multiplying by $\rho_1$ or $\rho_1^2$
thus pays the entire geometric series of
local (1).

For a further step use connected (2) on
the increased costs. The linear multipliers
are at most $C L^{1/2-3/5}$ on odd terms and
$C L^{1-6/5}$ on nonempty even terms. Indeed
$\rho_{r+1}/\rho_r=L^{-3/5}$, and the
minimum possible degrees are one and two
respectively. Use the same large $L$ as in
local (2), making the multipliers at most
one half. The nonlinear estimate with
$p_s\le C(1+y)^C$ pays the other half by
the choice of $Q_0$. A previously extracted
scalar is kept outside the induction. This
proves the bound $1/Q_0$ at every step.

Every newly extracted scalar has weighted
degree at least four. A single odd term,
two odd terms of the **same** chirality,
one even coordinate pair or an odd total
degree have nonzero charge modulo four.
There are no local odd terms of the opposite
chirality in this calculation. Thus in the
original radii the total scalar bound is
$$
       \frac{n^4}{Q_0}
       \sum_{\substack{1\le r\le N\\\mathrm{steps}}}
                   L^{-4r}\rho_r^{-4}
             \le \frac{d^4}{Q_0(L^{8/5}-1)} .                      \tag{4}
$$
On the remaining arrays at zero use the
absolute exponent and packing estimate in
[scalar §4](overlap_division_scalar_dec24.md)
with sum of additional costs at most
$C V_0/Q_0$. Use the unmarked denominator
of [target (2)](overlap_division_target_dec24.md).
The extra exponent in (4) is at most $C V_0$.
This proves (3). The two line types of the
coordinate exponential were summed together
**only** after the scalar degree test.

## 3. Absolute spectral consequences

For the other $j$ rows of chirality $\sigma$
and all $q$ opposite rows take counting norms
at most one, with arbitrary dependence on
the same field. Larger deterministic bounds
enter by multiplication. By (2), then the
exterior Cauchy–Schwarz bound in the $j$
coordinates, the only square sum needed is
on the two coordinate lists of sizes $j,q$,
with the $l$ local rows held fixed. This is
a sublist of the square defining $\|v\|^2$,
with row multipliers restored by division.
For $m=p+q$ and the original $a^{1/2}$ on
**each** of these $m$ rows, it follows that
$$
 \boxed{\displaystyle
   \frac1{\mathcal Z}\int
     |T(a^{1/2}f,a^{1/2}g)|_{\rm var}\,d\mu
       \le e^{C_0 V_0}Q^m(1+l)^l
                                a^{2l-m/2}.}                       \tag{5}
$$
Indeed $a^{m/2}\alpha^{-l}\gamma^{-j-q}=
Q^m(1+l)^l a^{2l-m/2}$. No selection of
a gauge field by a spectral event costs
a further factor. Each list can carry its
own spectator bounded by one in modulus.

For local rows of both chiralities choose
the more numerous one as the $l=p$ rows.
The remaining norms are at most $C d^2(1+y)^C$.
For a fixed compact support replace $d^2$
by its fixed volume bound. The exponent is
at least $m/2$. Thus, including both chiral
parts of every local row, at fixed period
or on delayed expanding periods one obtains
for $m\ge1$
$$
       \frac1{\mathcal Z}\int
           |T(a^{1/2}f,a^{1/2}g)|_{\rm var}\,d\mu
                       \le [C(1+m)a^{2/5}]^m .                    \tag{6}
$$
Use the same onsets as [profiles (1)](overlap_division_profiles_dec24.md)
increased for the fixed powers of $y,d$ and
$e^{C_0 V_0}$, absorbing at most $a^{-m/10}$.
The statement includes mixed lists with the
more numerous chirality local and the other
chosen from [paths (3)](overlap_spectrum_paths_dec25.md),
since its norm bound is polynomial on those
onsets. More generally (5) is useful whenever
$l>m/4$. With no restriction on locality or
chirality (5) with $l=0$ gives a polynomial
bound at every fixed order.

At total radius $R$ the sum on distinct
local tags in degree $m$ costs at most $R^m/m!$
times (6). Since $(1+m)^m/m!\le(2e)^m$,
on every fixed radius the nonempty series
tends to zero, with bound
$$
       \sum_{\substack{m\ge2\\\mathrm{even\ degrees}}}
           (2e C R a^{2/5})^m
         = \frac{(2e C R a^{2/5})^2}
                   {1-(2e C R a^{2/5})^2}
$$
once $2e C R a^{2/5}<1$. The uncentered fine
contact can also be marked by height. For one
pair its variation is at most
$a\|f\|\|g\|$, by orthogonal projection of the
two rows on the same singular spaces and
$E^T C=C E$. Multiply by its exponential
as in words (2), using the convolution on
unordered lists. The coefficient norm is
submultiplicative by expansion, and the
additional exponential has norm at most
$\exp\{C R^2 a(1+y+d)^C\}$. This is indeed
the physical marking of the uncentered
coefficients. To see it in a degenerate space,
multiply **both** source rows there by the
same formal scalar and collect powers. Each
contact and each centered pair there uses
the scalar squared, including on the kernel.
Consequently the nonempty uncentered ordinary
series still tends to zero. For the sixteen
fixed local types one can adjoin the corrected
equations, keeping their prescribed mixed
contact unmarked. The contact costs at most
$\exp(C_R y)$ by a raw maximum estimate, which
alone would not suffice. A sharper estimate
is given below.

## 4. Mixed local equation contacts

Use just the sixteen types and fixed compact
supports, with uniformly bounded profiles, as
in [contacts §1](overlap_spectrum_contacts_dec25.md).
Write $v_i$ for a local column before its
ordinary or equation multiplier. On any
background its norm is at most $C_B\sqrt y$.
For a term on $u$ equations and $u$ ordinary
tags the absolute value of the coefficient of
the mixed exponential is the absolute determinant
of the mixed block. Cauchy–Binet on its two
row lists and unitarity of $C$ bound this by
the product of the $2u$ column norms. Therefore
at radii $R$ for each kind its absolute sum
is bounded pointwise by
$$
       \sum_{\substack{u\ge0\\\mathrm{paired\ degrees}}}
               \frac{(C_B R\sqrt y)^{2u}}{(u!)^2}
                    \le e^{2 C_B R\sqrt y}.                       \tag{7}
$$
As $\log(1/a)=N\log L+\log n_0$ and $y=x+N\ell$,
this is at most $a^{-1/10}$ after delay.
Use (6) and the marked fine contact estimate
on the nonempty ordinary remainder. It still
vanishes in summed spectral variation at
arbitrary fixed radii. There is no equation
self-contraction. The surviving mixed terms
use the numerical limit in [limits §1](overlap_spectrum_limits_dec25.md).
No estimate here inserts spectral labels
inside the measured current of that limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
