# A subarea rank bound for changing an entire slab

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap D02 at C14 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December UTC.
Use [the original law, Wilson gap and half overlap](overlap_valence_target_dec23.md).
Operator norms are the counting norms on the complete fine
space. All ranks count complex slots.

## 1. Statement

Write $\ell=1+\log\beta$, $q=\ell^4/\sqrt\beta$ and
$L=\lceil\beta\ell^2\rceil$. Fix any cyclic interval of $L$
slices in one of the four directions. Let $U,U'$ have the same
marginal $\mathbb P_0$ in any coupling in which their links
are identical except possibly links incident to this interval.
For $0<\delta<B$ fixed take any
$$
                    N^{-B}\le m\le N^{-\delta}.
$$
Writing $R_m=mD_m^{-1}$, we obtain
$$
 \boxed{\begin{aligned}
 R_m(U)-R_m(U')&=J_m+E_m,\\
 \mathbb E\operatorname{rank}J_m
     &\le C_B A\beta^{-1/2}\ell^{12},\\
 \|E_m\|&\le C_B(m/q^2+N^{-2}),\qquad \|J_m\|\le3 .
 \end{aligned}}                                                       \tag{1}
$$
The last two norm bounds hold for every sufficiently large
$N$ on the coupling support. A single random rank budget
works simultaneously for all these masses. Changing $U$ on
the allowed links can be completely dependent on all other
links. In particular conditional resampling in the actual
vacuum is allowed. No lower bound on a singular value of
$D$ is required.

## 2. A local count for an analytic filter

Put $M=\Gamma D$ and $F=q^6(M^2+q^2)^{-3}$. Thus $M$ is
Hermitian, $M^2=D^\dagger D$ and $0<F\le1$. For a set $S$
of sites write $\chi_S$ for the coordinate projection retaining
all twelve slots there. Then
$$
              \mathbb E_0\operatorname{Tr}(\chi_S F\chi_S)
                                      \le C |S| q^4 .                \tag{2}
$$
Indeed [sharp projections (2)](overlap_sharp_projection_dec19.md),
blob **01d97baf244a523ccc2790e1eeece97cbc63c92e**, bounds the
expected count below $v$ by $CVv^4$ for $q\le v\le1$,
using dimension above the fixed small threshold. At
$2^j q<|M|\le2^{j+1}q$ the filter costs at most $2^{-6j}$.
Summing this geometric series and including the count through
$q$ gives $CV q^4$. The spin trace at a site is invariant
under the site signs restoring a translated thermal seam.
The expectation is therefore constant over the torus,
proving (2) for every prescribed $S$.

For any real site function $w$ of Lipschitz constant at most
one in graph distance and a sufficiently small fixed $c_0>0$,
$$
               \|e^{c_0 q w}F e^{-c_0 q w}\|\le 2^6.               \tag{3}
$$
Indeed [the sign expansion and exponential estimate (4)–(6)](overlap_spatial_filter_dec22.md),
blob **fab514213ca0ba8c9ecff284d84b747e0d55108b**,
use $1/2\le H^2\le49$. The same expansion at zero mass gives
$\|M(x,y)\|\le C e^{-c\,\mathrm{dist}(x,y)}$. Multiplying
this bound by $c_0 q\,\mathrm{dist}(x,y)$ times
$e^{c_0 q\,\mathrm{dist}(x,y)}$ and summing over either
endpoint bounds the conjugation error of $M$ by $q/2$
for small $c_0$. Each conjugated resolvent at $\pm\mathrm i q$
now has norm at most $2/q$. Multiply three of each and $q^6$.
Both signs of the conjugation are covered.

## 3. Approximating a restriction to inverse accuracy

Let $P$ be the spectral projection of $|M|$ through $q/4$.
Given any fixed $K>0$, take $S$ to be the interval in §1
enlarged by $\lceil C_K\log N\rceil$ slices in both directions.
Let $S'$ be its further enlargement by
$h=\lceil C'_K\log N/q\rceil$ on each side. Put
$G=\chi_{S'} F\chi_{S'}$ and take $B_1$ to be the projection
of $G$ for eigenvalues strictly greater than $1/2$. We prove
$$
 \boxed{\begin{aligned}
 \chi_S P &=Y+E,\qquad
 \operatorname{rank}Y\le\operatorname{rank}B_1
                           \le2\operatorname{Tr}G,\\
 \|E\|&\le N^{-K},\qquad
 \mathbb E_0\operatorname{rank}B_1
                  \le C_K A\beta^{-1/2}\ell^{12}.
 \end{aligned}}                                                       \tag{4}
$$
A cutoff on the small singular values of $\chi_S P$ using its
squared norm sum alone could lose a factor $N^{2K}$.

Here is the estimate at exponential accuracy. Write
$\gamma=(16/17)^3>1/2$. For $n$ a positive integer the map
$F^{-n}P$ has norm at most $\gamma^{-n}$. On the full space
let $Y=\chi_S G^n B_1 F^{-n}P$. The discarded part of
$G^n$ has norm at most $2^{-n}$. Also
$$
              \|\chi_S(F^n-G^n)\|
                      \le n\, 2^{6n} e^{-c_0qh}.                    \tag{5}
$$
To see this, transpose by the Hermitian adjoint and input a
unit vector supported on $S$. Let $w$ be distance from $S$.
After $j$ powers of $F$ the norm outside $S'$ is at most
$2^{6j}e^{-c_0 qh}$ by (3). Compare the two evolutions after
each multiplication by $F$ followed, for $G$, by projection
to $S'$. Their distance increases by at most this tail at
step $j$, since the projected multiplication is a contraction.
Summing gives (5). Thus the error in (4) is bounded by
$$
                   (2\gamma)^{-n}
            + n (2^6/\gamma)^n e^{-c_0 q h}.
$$
First choose $n=\lceil C''_K\log N\rceil$ so the first
term is at most $N^{-K}/2$, then increase $C'_K$ for the
second term. Both choices are independent of the field.
The trace estimate (2) costs at most
$$
    C_K A(L+\log N+(\log N)/q) q^4
                \le C_K A\beta^{-1/2}\ell^{12}.
$$
This proves (4), including for exact kernel vectors with
arbitrarily small tails on $S$. All projections and products
here are Borel by finite dimensional spectral calculus.

## 4. Resolvent comparison

Take $K=B+5$. A prime indicates the field $U'$. Set
$T=D_m'-D_m$. Choose the first enlargement constant $C_K$
in §3 so that
$$
                 \|T-\chi_S T\chi_S\|\le N^{-K}.
$$
Indeed truncating the Wilson sign series of §2 after
$\lceil C\log N\rceil$ terms costs $C e^{-c C\log N}$
in norm and leaves paths of length at most twice that
number. A path using any changed link has both endpoints
in $S$. The argument also holds across the seam.

The resolvent difference is $mD_m^{-1}T(D_m')^{-1}$.
The replacement of $T$ costs at most $N^{-K}/m$.
Use the exact separation into the three pieces with
projection pairs
$$
                 (P,1),\qquad (1-P,P'),\qquad (1-P,1-P'),
$$
on the left and right of $\chi_S T\chi_S$, respectively.
Each projection commutes with its corresponding inverse
by normality. On the last piece the two inverses have
norms at most $4/q$ because $|D_m|\ge |D|$, so its norm
is at most $32m/q^2$. On the first use $Y^\dagger$ in
place of $P\chi_S$. On the second use $Y'$ in place of
$\chi_S P'$. Their combined error costs at most $4N^{-K}/m$.
The sum kept has rank bounded by the sum of the two
ranks in (4), independently of $m$. Its norm is at most
two plus the total error. This proves (1).

In particular (1) holds, with changed constants, for
$D D_m^{-1}=(1-R_m)/(1-m)$, for each adjoint or complex
conjugate, and for any fixed product of such contractions
and $R_m$ with possibly different allowed masses. Telescope
the product without multiplying errors together.
For a fixed number of products the sum of the same rank
budgets suffices.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
