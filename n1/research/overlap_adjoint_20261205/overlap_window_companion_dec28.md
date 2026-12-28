# A sharp spectral line with a smooth second line in the original order

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **a9d699ba5990393a0472c17ef89e2cf9afce93ad**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Layers (1)–(4)](overlap_window_propagation_dec28.md)
  **cd02af70072da817d614abeb02d904c243aee2be**.
* [Trace §§1–3](overlap_window_trace_dec27.md)
  **194a8009477707e10bdaa255c48da74022fa6f0c**.
* [Endpoint (1), (4)–(5)](overlap_window_endpoint_dec25.md)
  **9c8fe481bdc96be0648e7b814fb8fcbeb39fa02f**.
* [Decay (1)–(4) and §4](overlap_window_decay_dec27.md)
  **2744ecf76ac37fc8f137dc6aca1c0f59a11a3952**.
* [Ratio (1)–(3)](overlap_window_ratio_dec27.md)
  **94b59c048195c2871d63062148639103103ca225**.
* [Jump §§1–3](overlap_window_jump_dec27.md)
  **d6019596a00ea041b45db95613308e755c1307c0**.
* [Pairs §2](overlap_window_pairs_dec27.md)
  **db984a03581aa0f7313980b9e4791db7bda145ec**.
* [Births §§1–2](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.

## 1. A trace bound for the companion

Use the common trajectory, fixed physical period, separation,
profile class and observation levels of Trace. The result of this
note uses the estimates **before** the sufficient test in Layers (2).
Write $q=q_N$, $\alpha=q/a$, $R=qK$ with $K=D^{-1}-1$,
and $Y$ as in Trace §2. The spectral height is $c=|D|$.
Let $w$ be smooth, zero on $[0,1]$ and one on $[2,\infty)$.
For $M>0$ set
$$
              R_M=R\,w(|D|/(a M)).
$$
The estimates also apply to a transition between arbitrary fixed
positive multiples of $M$, with the constants for that transition.
Write $P,Q$ for any pair of position projections at distance at
least $\rho>0$ in physical units. For layers used in the proof we
allow the separation $\rho$ to decrease, even below one lattice step.
Use $0<\rho\le d$, $d$ the period.

**Theorem 1.** For every integer $p\ge0$,
$$
 \boxed{\quad
    \alpha\,\mathbb E_0\|P R_M Q\|_1
       \le C_{p,d,w}\rho^{-3-p}\min(1,M^{-p}) .\quad}              \tag{1}
$$
For $p=0$ one also has the following bound on each invertible draw,
uniform in $M$, with $\mathbb E_0 W_N\le C_d a$,
$$
       \alpha\|P R_M Q\|_1
          \le C_{d,w}(\rho^{-3}Y+\rho^{-4}W_N),
       \qquad W_N=q^2 a^3\|D^{-1}\|_2^2 .                         \tag{2}
$$
The constants can use finitely many fixed derivative bounds of the
transition. The analogous estimate for $R-R_M$ uses $p=0$ and
includes the unfiltered term of Trace.

Here $\|\cdot\|_1$ is the trace norm, $\|\cdot\|_2$ the
Hilbert–Schmidt norm. The trace norm is needed because the other
ordered line may have an arbitrary jump at each distinct height.
Its operator norm is the useful bound after weighting by $c/a$.

### 1.1. A single Cayley transform

If $\lambda=aM>1$ there is no high contribution. Otherwise
$0<\lambda\le1$. Use Decay (4)–(6) and put
$$
     S=(1+\lambda K)^{-1},\qquad U=2S-1,\qquad
     T=(\lambda+(1-\lambda)D)^{-1},\qquad G=KS .
$$
Here $S$ denotes $S_+$ of Decay. The matrix $U$ is unitary by
skew adjunction. We have $S=1-\lambda G$, $T=1+(1-\lambda)G$.
We prove (1)–(2) first for $q G$ on the separated rectangle.

Choose $\phi$ equal to one up to distance $\rho/4$ from $P$,
zero from $\rho/2$ onward, linear in between. Let $J$ be outside
the two open $\rho/8$ tubes as in Trace. Using
$[\phi,G]=T[D,\phi]T$, split
$$
      P G Q=P T J [D,\phi] J T Q+P T H T Q,\qquad
      \|H\|\le C e^{-c\rho/a},\quad \|[D,\phi]\|\le C a/\rho .
$$
The exponential estimate holds also for bounded $\rho/a$ by
increasing the constant. On $P,J$ and $J,Q$ replace $T$ by
$(1-\lambda)G$. Each of these two blocks of $G$ has
$q$-weighted Hilbert–Schmidt norm at most $C\sqrt Y/\rho$ on
the draw. Indeed use a Lipschitz separator of cost $8/\rho$
on the two sets and
$[\psi,G]=S[\psi,K]S$ with $\|S\|\le1$.

Since $\|T\|_2\le\|D^{-1}\|_2$, the contribution of $H$ to
$\alpha q\|PGQ\|_1$ costs
$C(q^2/a)e^{-c\rho/a}\|D^{-1}\|_2^2\le C\rho^{-4}W_N$.
The other contribution costs $C\rho^{-3}Y$. This proves (2)
for $qG$, with the mean of $W_N$ from Decay (1).
For (1) with $M\ge1$, on just the first block use order
$j=p+1$ of Decay (5) with the separator of that block.
The block is unchanged by the $j$ commuting differences
since the separator difference is one. Thus
$$
           q\|P G J\|_{2,0}\le C_{p,d}\rho^{-p-1}M^{-p}.
$$
The other block has mean square cost $C_d/\rho^2$ after
multiplication by $q$. Cauchy–Schwarz proves the estimate
for the first term. The error has mean at most
$C_d a^{-3}e^{-c\rho/a}\le C_{p,d}\rho^{-3-p}M^{-p}$
since $M\le1/a$. For $M<1$ use $p=0$, increasing the constant
by at most a fixed power of $d$.

### 1.2. Powers and a smooth function on the circle

For $k\ne0$, set $n=|k|$. Between $P$ and $Q$ expand the $n$
unitary factors only until the first advance of distance at least
$\rho/(2n)$ beyond the preceding distance threshold. More precisely,
let $P_i$ be the sites within distance $i\rho/(2n)$ of $P$.
Use $P_0=P$ in this argument, with all site coordinates on the
intermediate layers. Insert $P_i+(1-P_i)$ after factor $i$
if all previous choices were the inner sets. The all-inner term
is zero since $P_n Q=0$. Every remaining term has one block
$P_{i-1}U^{\pm1}(1-P_i)$, with the two sets at distance at least
$\rho/(2n)$. Its trace norm bounds that of the product.
On such a block $U$ equals $-2\lambda G$ and for $U^{-1}$
take the adjoint in reverse order. The single-transform bound gives
$$
    \alpha(q/\lambda)\,\mathbb E_0\|P U^k Q\|_1
        \le C_{p,d} n^{4+p}\rho^{-3-p}\min(1,M^{-p}).
                                                                    \tag{3}
$$
The version on each draw has right side
$C_d(n^4\rho^{-3}Y+n^5\rho^{-4}W_N)$.

For an eigenvalue $\mathrm i t$ of $K$ put $x=\lambda t$.
The phase of $U$ is $z=(1-\mathrm i x)/(1+\mathrm i x)$.
On the circle use
$$
              h_\lambda(z)=\mathrm i x\,w((x^2+\lambda^2)^{-1/2}).
$$
This is identically zero near $z=-1$ and all angular derivatives
of any fixed order are uniformly bounded. In fact on the support
$|x|\le1$, and where a derivative of $w$ occurs the argument under
the inverse square root is at least $1/4$. Since
$c=(1+t^2)^{-1/2}$, the **exact** identity is
$R_M=(q/\lambda)h_\lambda(U)$. The Fourier coefficients of
$h_\lambda$ decay faster than any fixed inverse power uniformly,
by integration by parts on the circle. Its constant Fourier
coefficient drops out on $P,Q$. Summing (3) and its version
on the draw proves (1) and (2). This also works if the upper
plateau of $w$ is any constant. In particular a compactly
supported transition derivative times its argument is allowed.

## 2. The lower end in trace norm after selection

A further property of the companion will let us shrink its low
threshold while the sharp line has a fixed positive cut. On a single
cutoff selection, for all prescribed rectangles,
$$
 \lim_{M,M'\downarrow0}\limsup_N
         \alpha\,\mathbb E_0\|P(R_M-R_{M'})Q\|_1=0 .                 \tag{4}
$$
The limit superior uses this selection. We claim the same result
for the low transition $R-R_M$, since the differences agree up
to sign. No trace convergence of matrices of changing dimension
is assumed in (4).

### 2.1. Resolvents and their derivatives

Fix $\sigma\in\{+1,-1\}$ and write
$G_\sigma(z)=K(1+\sigma z\lambda K)^{-1}$ for real $z$ near $1$.
In this subsection a derivative is in $z$ at $1$. For every fixed
separated rectangle $P',Q'$ we use the Hilbert spaces of matrices
on that rectangle with norm $\|\cdot\|_{2,0}$. We first show that
$qP'G_\sigma(1)Q'$ is Cauchy in $M$ in the sense of (4) with
$\|\cdot\|_{2,0}$ in place of the weighted trace norm.
All positive order derivatives tend to zero in that sense.

Indeed in the eigenbasis of the Hermitian $\mathrm i q K$ the
multiplier on $q K$ for the $j$th derivative is
$$
       g_j(u)=\frac{j!(-\mathrm i\sigma u)^j}
                          {(1+\mathrm i\sigma u)^{j+1}},
       \qquad u=\lambda t,\qquad \mathrm i t\in{\rm spec}(K).
$$
For $j\ge1$, $|g_j(u)|+|u g_j'(u)|\le C_j\min(|u|,|u|^{-1})$
off zero. The same bound holds for $g_0(u)-g_0(\theta u)$
and its logarithmic derivative for $1/2\le\theta\le2$.
Consequently any sum of the corresponding terms at scales
$M=2^{-l}$ with coefficients of modulus at most one and
at most one such choice per $l$ has bounded multiplier and
bounded logarithmic derivative. Use the geometric sums on
either side of $|u|=1$. The scalar function of the eigenvalue
after multiplication by $qK$ is therefore uniformly Lipschitz,
including at zero. The spectral divided differences and a
position separator as in Pairs (2) bound the weighted
Hilbert–Schmidt norms of all these sums uniformly.

Select the scalar Gram entries for positive rational $M$, both
signs, all orders and the required countably many rectangles.
The same bounds for one more logarithmic derivative give local
Lipschitz control in $\log M$ in each of the norms. This extends
selection to all positive $M$. In each limiting Gram space,
successive dyadic differences of order zero sum unconditionally.
Otherwise there would be disjoint finite blocks each with norm
at least a fixed positive number after allowed coefficients.
The sum with independent random signs would have unbounded mean
squared norm by orthogonality of the signs. The same argument
forces each positive order to go to zero along the dyadics.
Using any one scale per dyadic interval gives the same contradiction
for a failure of the limit off the dyadics, using the difference
from the dyadic endpoint for order zero. Norms of finite
differences in this Gram space are the limits of their norms
before selection. This proves both assertions.

For $T_\sigma(z)=1+(1-\sigma z\lambda)G_\sigma(z)$ the result
persists on separated blocks since $\lambda\to0$ at fixed $M$.
The factorization in §1.1 applies for both signs. In its
$j$th derivative the main terms are
$$
          \binom{j}{i}P T_\sigma^{(i)} J [D,\phi]
                                     J T_\sigma^{(j-i)} Q .
$$
On both exterior blocks the $q$-weighted norms in mean square
are bounded at fixed $\rho$, uniformly for $M$ in a bounded
interval. Thus after multiplication by $\alpha q$ the
mean trace norm of the difference for order zero tends to zero
in (4) by subtracting the two factors in turn. For $j\ge1$
each product has a factor tending to zero, again by §2.1.
The terms with $H$ are negligible for fixed $\rho$: in the
whole space $\|T_\sigma^{(i)}\|_2\le i!\|D^{-1}\|_2$, by
$T_\sigma(z)=D^{-1}(1+\sigma z\lambda K)^{-1}$ and normality.
Use Decay (1). This proves the trace assertions for $qG_\sigma$.

### 2.2. Passing to the actual profile

For $k\ne0$, choose $\sigma$ the sign of $k$ and
$S_\sigma=(1+\sigma\lambda K)^{-1}$. Then
$$
    (q/\lambda)(U^k-1)
       =-2\sigma qG_\sigma(1)
          \sum_{j=0}^{|k|-1}(2S_\sigma-1)^j .
$$
Each term is a fixed linear combination of the derivatives in
§2.1 because
$G_\sigma^{(i)}=(-1)^i i!G_\sigma(1)(1-S_\sigma)^i$.
The identity term of $U^k$ vanishes on the rectangle.
For every fixed Fourier index the coefficient of $h_\lambda$
tends to that of $h_0$ as $N\to\infty$, independently of
the fixed $M$. At $x=0$ use $h_0=0$. The summable uniform
tails from (3) now give (4) by a finite Fourier truncation.
Any rectangle inside a prescribed separated pair of envelopes
inherits (4) by contraction on both sides. Countably many
rational envelopes suffice for arbitrary fixed positive gaps.

## 3. Consequences for ordered crossings

Use one charged mark at each of $t,u\ge\epsilon N$ with the
separation and joint position profile of Trace §1. Put a companion
filter $W$ on one line, either $w(c/(aM))$ or its complement,
and call the coefficient with the other line at $c$ by the name
$T_c(W)$ in the order of Trace. The choice of the line is free.
As usual the profile has factorization cost at most one.
We obtain for the high companion
$$
 \boxed{\displaystyle
        \mathbb E_0\sum_{c>0}\frac ca |T_c(W)|
                     \le C_{p,\epsilon,d,w,\Delta}\min(1,M^{-p}).} \tag{5}
$$
For the low companion the estimate holds with $p=0$, uniformly
down to $M=0$ through positive thresholds. For two corresponding
filters $W_M,W_{M'}$ of the same kind, the left side with their
difference tends to zero in the sense of (4).
In fact in Trace §3 the phase-weighted contraction has operator
norm at most $C_\epsilon\alpha$, and the trace norm of its partner
is bounded by $C_\epsilon$ times the trace norm in §1 or §2.
The Schur multiplication, transpose, charge matrix and two
determinant terms work without exchange of the filters.
This proves the claims. A kernel term uses the value of both
filters at zero, and has zero weight in (5). The full coefficient
keeps that term.

Fix countable lists of the levels, separated profiles as above,
periods and observed histories of Jump, including the rational
rectangles with Fourier factors for smooth tests off the diagonal.
On a common further selection the following conclusions hold.

1. All four ordered readings with a sharp cut at $b>0$ on one
   line and a smooth cut at $M>0$ on the other have limits on
   every bounded Borel history test, simultaneously for all
   $b,M$. Include singletons and either endpoint convention.
   The sharp high against the smooth high costs at most
   $C_p\min(1,M^{-p})/b$ in variation, also before selection.
   The sharp high against the smooth low costs at most $C/b$.
2. After the cutoff limit, at fixed sharp cut, the smooth
   threshold may go to zero by any sequence. On the sharp
   high part the resulting limit is in variation on history,
   uniformly over all sharp high thresholds $b\ge b_0>0$.
   On the sharp low part add the uncut-line limit of Pairs.
   At the other end the smooth high part vanishes by (5)
   and Decay. Sending $b$ to infinity kills the sharp high
   term uniformly in $M$.
3. At fixed smooth threshold, the sharp low threshold can
   decrease on every prescribed geometric grid of Jump with
   almost every starting log height, giving the smooth bottom
   on that line. The grids and fixed companion filters can be
   taken on countable lists in the simultaneous statement.

For item 1 apply Jump §2 to (5), first on rational $M$.
The positive controls on history used there apply by (2) and
Trace §3, with a positive error of vanishing mass. For the
uncut sharp line use the smooth joint selection of Pairs.
For an additional changing factorized profile take the uncut
readings and their Gram entries on that list as well, using
the same positive controls by the supremum of the profile.
For extension from rational $M$, the derivative of the high
companion in $\log M$ uses $-v w'(v)$ at $v=c/(aM)$.
Apply (2) to this smooth transition and (5) on the sharp high,
giving a uniform Lipschitz cost $C/b$. With the other line
uncut, use the two Hilbert–Schmidt estimates of Pairs (2)–(3)
for the same derivative. These estimates pass to the limit
on every fixed test. This proves the simultaneous extension.
For a smooth joint position test decompose on separated
rectangles and sum its absolutely summable Fourier expansion.
Item 2 follows from (4)–(5) and completeness in variation.
For item 3 the proof of Jump §3 uses the fixed smooth companion
in the second Hilbert–Schmidt estimate with cost
$\sup_v (|W(v)|+|vW'(v)|)$. This bounds the integral of
the variation of the jump discrepancy, so the summability
in Jump §4 is unchanged.

These results use two different functions on the two lines in
their original order. They give neither two simultaneous sharp
cuts in that order nor arbitrary relative shrinkage of a sharp
and a smooth cut to zero. The unresolved parts of the physical
family in D01.2 remain.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
