# The real boundary coordinates seen by the regular thermal response

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **d3e828cac66f06aca6209143c9f125992290a936**.

## 1. One set of tests for both masses

Keep [the physical law and (1)–(6)](overlap_common_end_dec22.md)
at **10272d170b5046cf2506a631217f8e9d8064bb54**, with
$\alpha=1/1000$, $\eta=\beta^{-\alpha}$,
$H_0=A\beta^{-1-\alpha/3}$ and the absolute frequency cutoff
$J=\lceil C_1(1+\log\beta)\rceil$ for sufficiently large $C_1$.
Write $\ell=1+\log\beta$, $H=A\ell^2/\beta$,
$L=\lceil\beta^{2\alpha}\rceil$ and $R_0=\lceil\beta^{1/20}\rceil$.
All finite decimals below are exact. Take
$m=e^{-t}$, $t\ge C_2 N(1+\log N)$, choosing $C_2$ sufficiently
large after the fixed test levels. The probability for choosing
the tests is $\mathbb P_m$ throughout.

Fix two opposite link cuts in time. Use the exact
[nonnegative split (2)–(3)](overlap_frequency_mixture_dec20.md)
and the two reflected halves $X,Y$ with identity crossing links.
Use $\xi$ for the shared variables. In particular per spatial
bond at a cut they contain a quaternion $y$ and a group element
$G$ with factors
$f(U^{-1}G)\exp(-\beta|U-y|^2)$ on the two outer links $U$
in these frames. Write $w_e=y_e/|y_e|$ using the unit quaternion
at the null exception. This use of $w_e$ for the reference link
is distinct from the bump convolution $w$.
At each end put the temporal links to identity inward from the
outer slice through depth $R_0$ by the corresponding sequence of
transported frames. Make the same choice to depth $d-1$ of
[the short intervals](overlap_common_end_dec22.md), with
$d=\lceil\beta^{3/4}\rceil$. No gauge change is made on the outer
slice. Denote the resulting spatial links by $U_j(e)$, $j=0$
at the outer layer. Both ends are included. Put
$$
       q_j(e)=\sqrt\beta\,|U_j(e)-w_e|,\qquad
       a_j(e)=\sqrt\beta\,\operatorname{Im}(U_j(e)w_e^{-1}).
$$
Here the imaginary part is the real triplet of a quaternion.
Use the counting inner products with the ordinary Euclidean
metric on these real coordinates. A sum on bonds $e$ includes
all positive spatial orientations and both ends.

At a fixed sufficiently large level take the following restrictions
on a half at fixed $\xi$.

* Use the tests of [inverse coupling (1)–(2)](overlap_length_sources_dec22.md)
  and of [the difference (1),(6)](overlap_common_end_dec22.md) at
  mass $m$. Include the sum $S_X$ of the positive log inverse
  spatial gaps of [source determinant §1](overlap_sewing_sources_dec20.md)
  bounded by $C_3 N(1+\log N)$. Require positive split support.
* For $n=L,R_0$ require
$$
 \begin{aligned}
  \sum_{0\le j\le n,\ e\ {\rm layer\ bonds}} q_j(e)^4
                                      &\le C A n^3,&
  \sum_{e\ {\rm bonds}} q_{R_0}(e)^2&\le C A R_0,\\
  \sum_{e\ {\rm bonds}}\beta^2(|U_0(e)-y_e|^4+|y_e-w_e|^4)
    +\sum_{f\ {\rm outer\ spatial\ faces}}\beta^2|1-w_f|^4
                                      &\le C A .                    \tag{1}
 \end{aligned}
$$
  Here $w_f$ is the ordered product of reference links.
  Each bond with $\log(1/f(U_0^{-1}G))>\beta^{0.05}$
  is marked. Require at most $C A\beta^{-1}$ such bonds.

For fixed large constants these simultaneous restrictions on
the **two** halves retain probability at least $1/2$. The first
bullet uses the cited expectations, translation and time reflection.
For the second use [rectangles (1)](overlap_rectangle_moments_dec13.md)
with sides $1,j$, $1\le j\le R_0$. The rectangle has chord
$|U_j(e)-U_0(e)|$. Its fourth expectation is at most
$C j^2/\beta^2$ by translation. Indeed integrate the bound for
the squared chord with threshold from zero to four, including
the error $C j^2\beta^{-1-1-1/440}$, and pay the exponentially
small failure probability. At the cuts conditionally $y$ is the
midpoint of the two links plus a centered real Gaussian with
coordinate variance $1/(4\beta)$. The same fourth estimate for
a single face controls the two links' difference, and
$|y-w_e|$ is no larger than the distance to either link.
Telescope each reference face through the corresponding outer
one. For the mark count, outside an event of probability at
most $C\beta^{-2}$ per bond the two outer links have chord
below a fixed sufficiently small constant. Then their bump
convolution is bounded below, and on the marked set the
first factor in its defining integral is at most
$e^{-\beta^{0.05}}$. This bounds the mark probability by
$C\beta^{-2}+C e^{-\beta^{0.05}}$. Markov and the union bound
prove the retention.

## 2. The observable needed after subtracting the linear trace

On any nonempty set at this level and common $\xi$ use
[trace cancellation §§1–2](overlap_sewing_trace_dec20.md).
At either mass $v=m,0$, write the two unitaries on each half as
$\widehat Z_X=(2P_X-1)Q_{\rm H}|_{E_+\mathcal H}$ and
$\widehat R_X=\widehat Z_X+2\Delta_X$ with
$\Delta_X=-2\mathrm i E_+ W_{X,v}Q_{\rm H}|_{E_+\mathcal H}$.
Use their respective means $Z,R$ on the pair. Write $P_J$
for the frequency projection of §1. The letter $P_X$ denotes
the multiplication symbol including its action on frequencies.
Then at **both** masses
$$
 \begin{aligned}
 \|\Delta_X-P_J\Delta_XP_J\|_1&\le C H_0,&
 \|\Lambda\Delta_X\|_1&\le C A,\qquad\Lambda(j)=(1+|j|)^{1/8},\\
 \|\Delta_X-\Delta_Y\|_{\rm HS}^2&\le C H,&
 \sum_{i\ {\rm symbol\ entries}}(1+h_i)^{14}|(P_X-P_Y)_i|^2
                                                       &\le C A/\beta .
 \end{aligned}                                                       \tag{2}
$$
Here $h_i$ is absolute integer frequency plus spatial separation
as in inverse coupling (2). Indeed the bounds at $m$ were tested.
For $v=0$ the same estimates follow since the slice condition
gives, by [source determinant (2)](overlap_sewing_sources_dec20.md),
$$
 0\le\log(p_{XX,m}/p_{XX,0})\le1,\qquad
                \|\Lambda(W_{X,m}-W_{X,0})\|_1\le1 .                \tag{3}
$$
The symbol is independent of the mass. Use $C_2$ sufficiently
large after $C_3$ as there. Only positive doubled weights have
been divided out.

Define a real scalar on each pair by the trace of the finite
difference, at mass $v$,
$$
 \begin{aligned}
 G_v(X,Y)&=\tfrac14\operatorname{Tr}(R^\dagger R-Z^\dagger Z)\\
   &=-\tfrac14\left(\|\Delta_X-\Delta_Y\|_{\rm HS}^2+
      \operatorname{Re}\operatorname{Tr}
        [(\widehat Z_X-\widehat Z_Y)^\dagger(\Delta_X-\Delta_Y)]
                                                           \right).
                                                                    \tag{4}
 \end{aligned}
$$
This follows from the Gram identity for the average of two
unitaries. The trace in (4) can use the compressions on both
sides by $P_J$ up to $C H_0$ by (2) and the uniform operator
bounds. In particular $|G_v|\le C H$ using the last bound in
(2), since through $J$ the squared Hilbert–Schmidt cost for
the background difference is at most $C J A/\beta$.
Also $|G_m-G_0|\le C$ by (3).

## 3. Linear maps at fixed shared variables

Fix **any** reference half $*$ in the tested set. Use $a_X$
restricted to $0\le j<L$. There are real-linear maps
$\mathcal D_*,\mathcal Z_*$ into matrices on $P_J E_+\mathcal H$
such that for $X$ in the same set, $a=a_X-a_*$,
$$
 \boxed{\begin{aligned}
 \|\Delta_X-\Delta_*-\beta^{-1/2}\mathcal D_* a\|_{\rm HS}^2
                                                        &\le C H_0,\\
 \|P_J(\widehat Z_X-\widehat Z_*)P_J
                -\beta^{-1/2}\mathcal Z_* a\|_{\rm HS}^2&\le C H_0 .
 \end{aligned}}                                                       \tag{5}
$$
The first line uses both masses with the **same** map, computed
at $m$. For either map $\mathcal M$ we have on real or complex
inputs $a$, with linear complex extension,
$$
 \begin{aligned}
 \|\mathcal M a\|&\le C\eta^{-2}\|a\|_\infty,&
 \|\mathcal M a\|_{\rm HS}&\le C\sqrt J\,\eta^{-2}\|a\|_2,\\
 \|\mathcal M a\|_1&\le C J\eta^{-2}\|a\|_1 .
 \end{aligned}                                                       \tag{6}
$$
On triplets the three input norms use the magnitude with the
indicated counting norm. In the following construction choose
the linear derivative of the adjoint link at $w_e$ in the tangent
direction $a_j(e)w_e$, and use the transposed derivative on
the reversed bond. All other differentiation is at the actual
doubled reference. For $\mathcal D_*$ differentiate the
compression of $-2\mathrm i E_+ W_*^{[\eta]} Q_{\rm H}$, and for
$\mathcal Z_*$ the compression of the full background unitary.
Restrict the inputs of both derivatives to the first $L$ layers.
Take the derivative of each adjoint factor for a real input
before complex extension. In particular no adjoint of a varying
complex input is used.

Here are bounds for these expansions. On a doubled Wilson stencil
a perturbation $B$ from the specified hops has Schatten norm of
order $p$ at most $C\|a\|_p$ for $p=1,2,4,\infty$, including
both copies. This follows by writing a bounded number of block
diagonals times unitary shifts. For the sign in $\mathcal B$
use its fixed gapped contour. For the two end row factors use
their individual half-integer Fourier modes, each with the
gapped resolvent representation of
[mixed (4)](overlap_cut_mixed_dec19.md). The same estimates apply
to the periodic multiplier for the background by
[crossing (2)–(3)](overlap_crossing_weight_dec20.md).
In detail on a fixed narrow angular strip the inverse of
$H_{II}\cos(\theta/2)-\mathrm i\sin(\theta/2)$ has bounded
norm, also on the full half double, uniformly in the stencil.
Each difference inserts $B\cos(\theta/2)$ between two inverses.
After the linear term the exact remainder has two insertions,
with one inverse taken at the changed stencil. The same identity
on the sign contour has insertions $B$. Hence the linear term
costs $C\|B\|_p$ in the indicated norm and the second remainder
$C\|B\|_4^2$ in Hilbert–Schmidt norm. For a Fourier coefficient
these bounds include $C e^{-c|j|}$ by shifting the contour.
Sum absolutely on the row and column. On the multiplier
compressed at $J$, allow the additional factor $C J^{1/p}$
on the linear estimate, $C\sqrt J$ on the remainder, by counting
the input frequencies of each shift. This proves (6) for the
background.

For the regular sandwich the extra inverses at $\pm\mathrm i\eta$
cost $1/\eta$ each. In the term with a squared inverse there
is a compensating factor $\eta$ by partial fractions. Thus a
first variation costs $C\eta^{-2}\|B\|_p$, and after the first
variation the Hilbert–Schmidt error costs
$C\eta^{-3}\|B\|_4^2$. Indeed telescope in the product first,
expanding the single difference to second order by the inverse
identity, and use one further first difference on the outside
factors still evaluated at the changed stencil. The same
Schatten product bound applies to the two first differences.
No invertibility on an intermediate segment is required.

For clarity, in these comparisons one can ignore differences
on hops at depth at least $L$ at Hilbert–Schmidt cost
$C\sqrt{Ad}\,\eta^{-C} J e^{-c\eta L}$ for the short ends and
$C\sqrt A\,J e^{-c L}$ for the full background. In an inverse
difference place a weight exponential in distance from the
chosen boundary at exponent $c\eta$ on the short ends.
The doubled Wilson shift changes by $O(c\eta)$, the sign by
$O(c\eta)$ on the contour and the regular inverse remains of
norm at most $2/\eta$ by taking $c$ small. The two adjacent
legs of each reflected crossing have equal weights. These are
the conjugations of [transmission (5)](overlap_frequency_transmission_dec20.md)
with both signs allowed. Each telescoped term from a distant
hop to the compressed end gains $e^{-c\eta L}$, with the
Fourier coefficients of the rows still summable. In the full
background use a fixed exponent with distance to the nearer
end, gaining $e^{-c L}$ and counting the rank at the boundary.
For the **second** remainder with several hop differences, expand
from the reference on one side until a distant insertion or
the second near insertion occurs. In a term with a distant
insertion after a near one, the intermediate restricted hopping
difference has bounded conjugated operator norm, since it is
still a bounded nearest-neighbor stencil. This proves the
stated errors using only inverses at the two actual samples.
In the full background center the frames so every temporal
link through depth $L$ is identity. The unmatched bonds are
distant. The same row and inverse argument bounds the distant
**operator** error by $C\eta^{-C}e^{-c\eta L}$ and $C e^{-c L}$
respectively, without the square-root volume factor.

For the remaining stencil difference the fourth norm to power
four is at most $C A L^3/\beta^2$ by (1). Replacing that
difference by the indicated linear hop costs
$C\sqrt A L^{3/2}/\beta$ in Hilbert–Schmidt norm. Indeed the
real part of $U_j w_e^{-1}-1$ is $-q_j^2/(2\beta)$ and the
adjoint action is quadratic in a unit quaternion. All resulting
squared remainders are bounded by
$$
       C A J\eta^{-6} L^3/\beta^2+C A\beta^{-10}\le C H_0 .
$$
Apply [the low momentum difference (1)](overlap_common_end_dec22.md)
on these two samples, using the outer links of (1), and restore
the frequency tail by (2). This proves (5) at $m$, and (3)
proves the same comparison at zero.

## 4. A single real quadratic form

Let $\widetilde a$ be $a$ with each triplet projected onto the
ball of radius $\beta^{0.01}$. From (1),
$$
 \sum_{0\le j<L,\ e\ {\rm layer\ bonds}}
    |a_j(e)-\widetilde a_j(e)|^2
          \le C A L^3\beta^{-0.02}.
$$
Thus (6) permits replacement by the difference of these clipped
arrays in (5), since $J\eta^{-4} L^3\beta^{-0.02}=O(\beta^{-\alpha/3})$.
For any real $b$ put
$$
 Q_*(b)=-\tfrac14\left(\|\mathcal D_* b\|_{\rm HS}^2+
     \operatorname{Re}\operatorname{Tr}[(\mathcal Z_* b)^\dagger
                                                       \mathcal D_* b]\right).
$$
By (2),(4)–(6) and Cauchy–Schwarz,
$$
 \boxed{\displaystyle
 \left|G_v(X,Y)-\beta^{-1}Q_*(\widetilde a_X-\widetilde a_Y)\right|
                      \le C\sqrt{H H_0},\qquad v=m,0 .}             \tag{7}
$$
Both maps can use a reference sampled independently from the
same half marginal conditional on $\xi$. For the associated
symmetric bilinear form, write $Q_*(b,c)=\langle b,h(c)\rangle$
by polarization. If $c=\widetilde a_Y-\widetilde a_*$ then
$$
   \|h(c)\|_2\le C\sqrt{A}\,\beta^{0.003},\qquad
   \|h(c)\|_\infty\le C\beta^{0.016}.                               \tag{8}
$$
For the first use (5), (2) and (6) for a difference of arrays
to get a bound $C\sqrt A\,\ell$ on the two matrix norms in
Hilbert–Schmidt class for $c$. Apply the Hilbert–Schmidt estimate of (6)
to the other slot, using $\sqrt J\,\eta^{-2}\ell\le C\beta^{0.003}$.
Both arguments of the difference in (7) can be centered this way.
For the sup norm test a
single triplet in the trace norm estimate in (6) against the
operator norm estimate on $c$. The bound is
$C J\eta^{-4}\beta^{0.01}\le C\beta^{0.016}$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
