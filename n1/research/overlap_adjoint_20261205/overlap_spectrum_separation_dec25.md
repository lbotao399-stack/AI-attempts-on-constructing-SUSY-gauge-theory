# The absolute high-energy error for separated renormalized marks at zero mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [exterior (1)–(7)](overlap_spectrum_exterior_dec25.md)
through **6a251c491b84fe0a980f734726d90e1771dcd7ef**,
[filter (1)–(4)](overlap_current_split_filter_dec24.md),
blob **7a3d484d073e32afb22210318a55db72c6212c2d**,
[the separated comparison (3)–(4)](overlap_current_split_separated_dec24.md),
blob **ba9e20ee66223752aec566e1f25099cf643ceb99**,
and [the common limits](overlap_spectrum_limits_dec25.md),
blob **2f19428dc3e6a3ba6589a983ed6b1277fa321221**.
Work at each fixed period of those limits.

## 1. Slots with their original powers

Take $b$ microscopic renormalized insertions as
in [continuation §2](overlap_division_continuation_dec25.md).
Require the physical supports of the distinct
tests to have mutual distance at least $\Delta>0$.
A bilinear at one argument is **one insertion
with two slots**. Use the centered raw words of
[insertions §2](overlap_division_insertions_dec24.md)
and the exact orientation matrices
of [inverse (6)–(7)](overlap_division_inverse_dec24.md),
blob **f12ef0115a40495304f9fa842698258455c299b8**.
At each position keep the two original ordered
slots together, including the color sum and
the spin matrix. The coefficient at that site
in stencil units for a reference of bounded
size is bounded by
$$
          C a^4 L^{(w+1/100)N}
                \le C' a^{4-w-1/100},\qquad
                   w=7/2,\ 3 .                                    \tag{1}
$$
The odd stencil $F/(h t_N)$ costs at most
$C(1+y)^C$, $y=x_N$, at every admitted field.
The two-slot stencil has fixed size $h^{-2}$.
The remaining factors are the single even
scalar subtractions of [scalar (1),(6)](overlap_division_scalar_dec24.md).
Indeed the initial two-argument preimage and
all nonlinear scalar subtractions vanish by
separation as in limits §5. Each single
subtraction has absolute value at most
$C_d (1+y)^C a^{-4}$ on the unit test ball.
For this bound the degree-one per-anchor
increment and its newly extracted scalar are
bounded by $C a^4 L^{(w+1/100)N} (C L)^r$
at $r$ steps for the even insertion. Use
linear (1) with parent counts and the raw
initial bound, allowing a polynomial in $1+y$
at the first step. Sum the scalar over
$n^4 L^{-4r}$ anchors, $n=d/a$, using
$C L^{-3}<1$. The single odd scalar is zero.

By exterior (2)–(5), for any $m$ individual
coordinate slots the integral of the absolute
centered word, in vacuum units, is at most
$$
                 e^{C_0 V_0} (Q/a)^m .                             \tag{2}
$$
This also bounds its common-list variation.
Consequently a fixed-degree expression formed
from the tested words by choosing some disjoint
pairs of slots and replacing them by numerical
kernels of operator norm at most $C a^{-c}$
costs at most a fixed power of $a^{-1}$ in
the integrated absolute norm. For example,
for $0\le c\le2$ one can use $C_{b,d}a^{-9b}$.
Indeed the sum over positions and scalars
costs at most $[C(1+y)^C a^{-4}]^b$, and the
remaining slots and pairs together at most
$[C(1+y)^C/a]^{2b}e^{C_0V_0}$ by (2).
Absorb the fixed powers of $1+y$ by $a^{-b}$.
An arbitrary spectator bounded by one may
depend on all links. This argument includes
the original charged and accidental kernels.

## 2. Cross contractions only

At invertible fields write $K=D^{-1}-1$.
Let $b_\lambda$ be the second multiplier in
filter (2) at the fitted $\beta=\beta_{\rm bare}$,
using $\ell_\beta=1+\log\beta$ there to
distinguish the logarithm from the fixed
coupling step. It is supported in
$$
             |D|<\Lambda,\qquad
        \Lambda=2a\beta\ell_\beta^2,\qquad
        \lambda=a\sqrt\beta\,\ell_\beta^{3/2}.
$$
Define $H_\lambda=(1-b_\lambda(|D|))K C^{-1}$
by continuity of its scalar operator factors
on the kernel, with value zero there. This
is the chirality-changing part of filter (1)
at mass zero, since $C^{-1}$ is chirality
preserving and $K$ reverses chirality.
Use the projection to the same off-diagonal
blocks on the approximant $P$ in filter (3).
It preserves the range, skew relation and
error bound. The assumptions in the proof
of filter (3) are the original uniform Wilson
gap and the two-sided bounds on
$\beta/\log(1/a)$, present here. Thus
$$
          \|\mathbf1_U H_\lambda\mathbf1_V\|
                   \le C_{\Delta,P} a^P\qquad (P>0)                \tag{3}
$$
if $U,V$ are site supports at physical
distance at least $\Delta$. Indeed the
approximant has physical range at most
$C/\ell_\beta$. The norm on all sites is
at most $C/\lambda$, by (1) of filter and
$|1-e^{-t^2}|\le\min(1,t^2)$ with the
stated smooth cutoff. Only the error,
not the full norm, is used across the gap.

At each choice of original positions and
spin-color slots, let $\mathcal T$ be the
centered polynomial on separate auxiliary
odd sources $\theta_i$ in that order,
**including** its vacuum coefficient.
The entries of $H_\lambda$ below are
evaluated on those actual slots. Define
$$
     \mathcal T_{\lambda}=
       \exp\left\{-\sum_{\substack{i<j\\
                             \mathrm{different\ insertions}}}
                  \theta_i\theta_j(H_\lambda)_{ij}\right\}
                   \mathcal T .                                    \tag{4}
$$
Read the desired ordered coefficient and
restore all the scalar terms, signs, site
weights and numerical factors of §1. Denote
the resulting normalized integrated functional
by $F_{N,\lambda}$. On a field of positive
Pfaffian (4) keeps $K C^{-1}$ inside a
single bilinear, and replaces it by
$b_\lambda(|D|)K C^{-1}$ between distinct
insertions. The input in (4) is always the
undivided polynomial. On a kernel of
dimension $r$ it has the compulsory exterior
top on those $r$ slots, with the signed
complementary products of [words §2](overlap_occupied_words_dec24.md).
One can expand that top over the assigned
source positions first. On all remaining
positions the original centered contraction
is the one on the orthogonal complement.
The subtracted kernel annihilates the zero
space. Hence the same replacement applies
on that complement, retaining every selection
of the $r$ positions and its permutation.

For two bilinears, the coefficient on four
distinct auxiliary labels in (4), at positive
Pfaffian and before any scalar terms, is
$$
       p_0\big[
         A_{12}A_{34}
        -(A_{13}-H_{13})(A_{24}-H_{24})
        +(A_{14}-H_{14})(A_{23}-H_{23})\big],                       \tag{5}
$$
where $A=K C^{-1}$ and $H=H_\lambda$ on
the four slots. The first term is unaltered.
In a four-dimensional kernel only the
original saturated coefficient occurs.
In a larger kernel the coefficient is zero.
There is no two-dimensional kernel by
[words (5)](overlap_occupied_words_dec24.md)
and quaternionic pairing. These statements
allow coincidences of the coordinate rows
within a bilinear. The determinant signs
in (5) are those of the original slot order.

## 3. A convergent low sum with a growing upper endpoint

For every fixed $P>0$ the integrated absolute
difference in vacuum units at degree $b$ is
at most
$$
                      C_{b,d,\Delta,P}\, a^P .                     \tag{6}
$$
Indeed expand (4) less its constant multiplier.
Every term uses at least one (3). Apply that
bound with exponent $P+9b+2$, and use §1
for every other factor. The number of terms
depends only on $b$. The same estimate applies
to the terms with single scalar subtractions
restored. There is no division by $p_0$.
At separated support it is immaterial if
the original known fine contacts are
restored first, provided contacts internal
to a bilinear retain its stated prescription.
Use partitions into separated product boxes
and the argument of [limits (4)](overlap_spectrum_limits_dec25.md)
for a joint test on the separated set. The
right side in (6) then acquires the
$C^{10b+2}$ norm and a constant for those boxes.

By (6) and limits (3)–(4), $F_{N,\lambda}$
converges to the same $F_d$ on the separated
set. This includes every mixed assignment of
the two kinds of renormalized mark. The variables
not separated within a local insertion are
untouched. The high error in (6) uses the
summed smooth filter. It is not total
variation over arbitrarily marked high pairs.

One can shorten the growing upper endpoint
to $C_{b,\Delta,P}a\log(1/a)$ for any **one**
prescribed accuracy $a^P$. To verify this,
in the analytic argument of filter §2 put
$L'=B\log(1/a)$ and
$\lambda'=A a\sqrt{L'}$ in place of the two
parameters $L,\lambda$ there. Use
$b'(x)=e^{-x^2/(\lambda')^2}
\chi(x/(2\lambda'\sqrt{L'}))$. The changes
to the high kernel from the cutoff tail and
the degree $\lceil10\sqrt{L'}/\lambda'\rceil$
cosine truncation cost at most
$$
       C e^{-L'}/(\lambda'\sqrt{L'})
              + C(\lambda')^{-3} e^{-6L'} .
$$
The omitted long sign walks cost at most
$C a^{-C}e^{-10/(Aa)}$ as there, uniformly
for fixed $A,B$. Take $B>P+9b+10$ and then
$A$ so large that the total path range
$C_3(10/A+a)$ in physical units is below
$\Delta$. This gives (6) with the indicated
accuracy and upper endpoint $2ABa\log(1/a)$.
In this assertion the multiplier can depend
on the requested accuracy. The original (6)
uses one multiplier for all fixed powers.

The proof does not by itself bound the limit
of the low sum at a **fixed** physical band,
or its further restriction as the lower
physical window shrinks.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
