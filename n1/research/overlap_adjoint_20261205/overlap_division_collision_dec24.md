# Microscopic collision coefficients and the complete nonscalar reentry for current and pair sources

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17, C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [connected (1)–(3)](overlap_division_connected_dec24.md)
through **b172e5c8b9887f06df1c6cfe0cc4c9efdd3c1faf**,
[tests (3)–(6)](overlap_division_tests_dec24.md)
and [inverse (2),(6)](overlap_division_inverse_dec24.md).
All maps below include the packing. The scalar
contributions of each step will be retained separately.
We prescribe the quadratic coefficient in the **initial
exponent**. No other nonlinear field-dependent change of
these sources will be needed for reentry.

## 1. Radii and the linear solution

Let $q_j\ge0$ have sum at most one over the labels.
Use
$$
  \alpha=2/5,\quad \gamma=1/25,\quad
  r_{s,j}=r q_j L^{\alpha s},\qquad |G|_s=\|G\|_{s,r_s}.             \tag{1}
$$
Here $r>0$ will be fixed after the unmarked constants.
Take each label to be one of the physical currents or
an independent bilinear with bounded reference vector
$v_0$ in inverse §3, and one profile. Use the same
radius convention for a list of numerical coordinates
at each root, summing their norms by label set and
then taking the supremum over roots. Unless specified
otherwise, coefficients of different label sets are
separate. Vanishing radii may be dropped, or recovered
by continuity. Passing from $r_{s+1}$ to $r_s$ gains
$L^{-\alpha k}$ at external degree $k$. Both the
linear and product operations respect total degree,
including the scalars. We have, with a fixed $P$,
$$
                    p_s\le P L^{s/100}                              \tag{2}
$$
since $x_{s+1}=x+(s+1)\ell$ and
$\log S_y=(\log\log y)^2$. The same inequality
holds with any fixed positive exponent in place
of $1/100$, with its own constant.

Write $J_s$ for the degree-one nonscalar array.
At root $o$ and on each label its value is
$a_s^4 D_s^o C_{s,0} v_0$ acting on its profile.
The matrices and column use the parity of that
label. Then
$$
 \mathcal T_s J_{s+1}=J_s,\qquad
 |J_s|_s\le C_J r L^{-9s/100}.                                      \tag{3}
$$
Indeed $a_{s+1}^4=a_s^4 L^{-4}$, and the next
factor in $C_{s+1,0}$ on the left is $M_s^{-1}$.
Apply tests (4) at each parent, and tests (5) and
inverse (7) for the bound. The two decay exponents
in (1) are $4-w-1/100-\alpha$, namely $9/100$
and $59/100$. Formula (3) uses the physical
smearing, including its site volume.

## 2. Removing the regenerated pair reading

Use brackets with subscript $k$ for external
degree $k$. At degree two first run the following
recursion **towards the coarse lattice**, starting
at $Q_N=0$. For $s=N-1,\ldots,0$ put
$$
 \begin{aligned}
   A_s &=\mathcal T_s Q_{s+1}+[\mathcal N_s(J_{s+1})]_2,\\
   z_s^o&=P_3^{\rm c}(A_s^o)_{\rm even},\qquad
   Q_s^o=A_s^o-D_s^o z_s^o .                                        \tag{4}
 \end{aligned}
$$
Here even refers to field parity, so it includes
two odd labels and two even labels. $P_3^{\rm c}$
tests both profiles on the common lift as in
tests §2. The output $z_s^o$ is numerical, indexed
by the ordered label pair and the six orientations,
and uses neither profile as data. The column acts
on the **two original profiles** of this label set.
A pair of different parities has $z_s^o=0$.
The odd total parity has the better linear estimate
without a projection. Keep every component allowed
by charge in (4). In particular a charge-two pair
is included.

By tests (5), $P_3^{\rm c}(Q_s^o)_{\rm even}=0$
at each root. On this subspace the linear factors
in (4), including the subsequent bounded projection
and subtraction, are at most
$$
        C L^{1-9/10-2\alpha}=C L^{-7/10},\qquad
        C L^{1/2-2\alpha}=C L^{-3/10}
$$
for even and odd respectively. For the product
in (4) use connected (3) and (2),(3) above.
Consequently
$$
 |Q_s|_s+|z_s|_s
   \le C L^{-3/10}|Q_{s+1}|_{s+1}
        + C P C_J^2 r^2 L^{-17s/100}
   \le K_2 r^2 L^{-2\gamma s}.                                      \tag{5}
$$
The first $C$ is fixed before $L,h$. Choose $L$
to make $C L^{-3/10-2\gamma}\le1/2$ and then
$K_2\ge 2 C P C_J^2$ for the second term.
This proves the last inequality by induction.
For example, iterating the first inequality from
any $t>s$ bounds the propagated input term by
$(C L^{-3/10})^{t-s}|Q_t|_t$.

Now use the **opposite** order, from $0$ to $N$.
Set $v_0^o=0$ for the degree-two coordinate
(distinct from the degree-one reference vector),
and assign at every child $u$ of $o$
$$
    v_{s+1}^u=L^{-4} M_s^{-1}(v_s^o-z_s^o) .                         \tag{6}
$$
Use the even matrices. The two odd signs of a
joint lift cancel. In these frames (6) unrolls
on the ancestors $o_t$ of $o_s$ to
$$
 v_s^{o_s}=-
     \sum_{\substack{0\le t<s\\\mathrm{ancestor\ levels}}}
                          L^{-4(s-t)} C_{s,t} z_t^{o_t}.             \tag{7}
$$
In particular the $M_t^{-1}$ acts first on
$z_t^{o_t}$. The cost in (1) per preimage step
is at most $L^{-99/100+2\alpha}=L^{-19/100}$.
Thus
$$
 |v_s|_s\le K_2 r^2 L^{-2\gamma s}
                 \frac{L^{-11/100}}{1-L^{-11/100}} .                \tag{8}
$$
Truncating to ancestor distances below $d\ge1$
leaves the same bound with $L^{-11d/100}$
in the numerator.

The initial change at each site $u$ is exactly
$D_N^u v_N^u$ in the exponent. It uses an
ordered raw color-contracted pair divided by
$h^2$ times both tests at $a_Nu$. If the labels
are odd use their source order in both (4)
and this term, including the minus from having
passed a source through an odd letter in the
original product. In particular one does not
insert a second exterior-order sign in (6).
For disjoint profile supports this change vanishes
identically. The coefficient can depend on the
unmarked history, the root and the two orientations.
It is independent of all other labels.

The **actual** degree-two nonscalar array $H_s$
from this initial change satisfies
$$
 \begin{aligned}
 H_s^o&=Q_s^o+D_s^o v_s^o,\\
 H_s&=\mathcal T_s H_{s+1}+[\mathcal N_s(J_{s+1})]_2,\qquad
 |H_s|_s\le K_H r^2 L^{-2\gamma s}.                                  \tag{9}
 \end{aligned}
$$
At $N$ this is the initial condition. At any
parent, tests (4) takes the $D_{s+1}v_{s+1}$
part of the linear term to $D_s(v_s-z_s)$.
Adding $A_s$ gives the first line exactly.
Only the degree-one inputs can enter the
nonlinear term of degree two. The estimate
uses (5),(8). Even at fixed period it would
be incorrect to omit the $D_sv_s$ part of an
intermediate integration. Its scalar and its
subsequent products also enter.

## 3. All remaining degrees at once

Write $G_s=J_s+H_s+R_s$ with $R_s$ of
external degree at least three. Use
$$
       R_N=0,\qquad
       R_s=\mathcal T_s R_{s+1}
                        +[\mathcal N_s(G_{s+1})]_{\ge3}.             \tag{10}
$$
The zero input here refers to the bare exponent.
It retains all products upon exponentiating.
For $s<N$ this is exactly the remaining part of
the marked step. In particular a term consisting
of one degree-two correction and one current on
the same support is an input to (10).

For $r$ small uniformly in the cutoff and period
one has
$$
 \boxed{\displaystyle
     |R_s|_s\le K_R r^2 L^{-\gamma s},\qquad
     |G_s|_s\le K r L^{-\gamma s}.}                                 \tag{11}
$$
Indeed choose $K>2C_J$ and $L$ large enough
for $C L^{1-3\alpha-\gamma}\le1/2$ with the
linear constant of connected (2). For an input
satisfying (11), $p_s |G_{s+1}|_{s+1}$
is bounded by $PKrL^{-\gamma} L^{-3s/100}$.
Take it below $1/2$. Then
$$
 |R_s|_s\le C L^{-1/5}|R_{s+1}|_{s+1}
                 + P K^2 r^2 L^{-7s/100}.
$$
Take $K_R\ge2 P K^2$ and $r$ small enough for
$r(K_H+K_R)\le K-C_J$. This proves the induction,
starting with the raw coefficients. Fixed larger
output support exponents are allowed throughout
by choosing their reserves before $L$. Thus the
regular derivative tests and the prescribed
exceptional value tests continue to hold for
arbitrary depth, with every unmarked integration
parameter unchanged. No step differentiates
a moving indicator.

The sum of the nonscalar bounds at levels
$s\ge d$ in (11) is at most
$K r L^{-\gamma d}/(1-L^{-\gamma})$.
This is a bound per root in (1). In particular
at the fixed physical radii $r q_j$, degree $k$
has the additional factor $L^{-\alpha k s}$.
At half of these radii the entire tail of
degrees at least $k$ costs at most
$2^{-k} L^{-\alpha k s} K r L^{-\gamma s}$.
The estimates hold for every finite label list
and are compatible under restriction, by (4)
and (6) and the exact exterior computation.
They give absolute convergence of the corresponding
positive-degree series on this ball. To use the
sum over space on terms with no remaining fields,
one still needs the scalar subtraction. These
bounds do not estimate a general conditional
expectation over the retained gauge field.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
