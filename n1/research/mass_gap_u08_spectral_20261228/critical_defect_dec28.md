# A mixed moment for the kernel and the comparison error

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. XuGap U1.U08, U1.U09 and adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **0e9f38562594c3a9f8cc610157f296efaf240a95**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Compression §§1–3](critical_compression_dec28.md)
  **6edc10382176e85ec733d771383ed4fd739c6afe**.
* [Interval §§1–4](../overlap_adjoint_20261205/overlap_window_interval_dec28.md)
  **813d57fed03586e065210e45446d9dc5c73369c2**.
* [Choice §§1–4](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-common-original-bare-trajectory-all-Holder-height-diagonal-dec28.md)
  **dabe7e1ee8fe6b747bb9f8aa7e4e69a5977d0a20**.
* [Common (1)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Sharp §§1–2](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-actual-probe-sharp-unmarked-mass-and-Holder-height-concentration-dec28.md)
  **757f8847f90e2da77cedea5cb080487a1c22673c**.
* [Probe (1)](../overlap_adjoint_20261205/overlap_window_probe_dec28.md)
  **90621c1d3cae139592526bc8cb0ccfd48105dca5**.
* [Isometry §1](../overlap_adjoint_20261205/overlap_window_isometry_dec28.md)
  **e5e39506ee4c2425cce3bf2e9c3134696f238e59**.
* [Product §§1–4](../overlap_adjoint_20261205/overlap_window_product_dec28.md)
  **4774b4c3854cf5ecaeb64a7b9c8e9f87d5cc4264**.
* [Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.

## 1. Inputs and orders of choice

Use Compression §§1–3 throughout. Brackets are integration over the
actual gauge and history $d\mu$ **before** the vacuum, with only the
original division $\mathcal Z^{-1}$. Thus $[p_0]=1$ and $[1]$ need
not be bounded. Work on the actual terminal plateau with index
$J\ge6$, fixed period and output $s$ chosen as in Interval §1 before
taking candidate $N$ arbitrarily late. All constants can depend on
this entire fixed data. Write
$$
 x=x_N\asymp \beta_N,\quad a=a_N,\quad q=a/\beta_N,\quad
 \eta=1/(4J).
$$
Here $x$ is affine in $N$ and $a$ decays exponentially in $x$.
$P_N$ denotes a polynomial upper bound in $x$, allowed to grow a
fixed number of times. A rapid quantity $\epsilon_N$ is bounded
by $C_b x^{-b}$ for each fixed $b>0$. We can take square roots or
pay fixed polynomials with such errors.

Use the permitted strengthened selection of Choice §§1–4, made
before fixing the ratios. This follows the same original bare data
and fit in Common (1). There is no assertion for previously fixed
auxiliary ratios. Interval (2), Choice §3, Sharp §1 and Probe (1)
give, with $B=T+F$,
$$
 \begin{aligned}
 \|B\|+\|F\|&\le\sqrt q\,P_N,& \|T\|^2&\le C q x^\eta,\\
 [P_s(\varnothing)] + q\sum_e[P_s(e)]&\le C,&
 \sum_i\left([P_s(F_i)]+q\sum_e[P_s(F_i,e)]\right)&\le\epsilon_N .
 \end{aligned}                                                      \tag{1}
$$
The index $i$ runs through the fixed output coordinates of both
chiralities. Row and operator bounds imply the displayed matrix
bounds with constants at fixed output. Factors of $\beta_N$ from
changes of units in the rapid errors cost at most a polynomial.
Both $T$ and $F$ preserve chirality and paired reality by Interval,
Isometry and Product. In particular each $F_i$ is chiral.

On the full-column stratum use the frame in Compression §2.
Write $h=t+f$ on its last rows by applying precisely the same
rotation and row selection to $T$ and $F$. For each such row
$f_i$ in this frame, its two costs in the last estimate of (1)
are bounded by the corresponding sums over all original $F_i$.
Indeed at each draw apply the positive quadratic form assertion
in Compression §2, bounding a unit row by the trace of the
corresponding positive matrix. Thus the adaptive choice requires
no new propagation estimate.

## 2. Removing the kernel piece of a discrepancy row

There are unique paired coefficients $\tau$ with
$f\Pi=\tau H\Pi$, since $H$ restricts to a bijection on the kernel.
Use $g=f-\tau H$, so $g\Pi=0$. For $r=0$, take $\tau$ empty.
We claim
$$
 \left[\kappa\left(\|\tau\|^2+q\|gK\|^2+
                  q\|\tau\|^2\|hK\|^2\right)\right]\le\epsilon_N.   \tag{2}
$$
In particular this estimate allows arbitrarily poor conditioning of
$H$ on the kernel. Only the weighted quantities will be used.

Fix a line of $f$ with representative $u$. Write its coefficient
against the $j$th line of $H$ as a quaternion of norm $d_j$, so
the squared complex row norm of its coefficient is $\sum_j d_j^2$.
The following three choices of complete subsets prove (2).

1. In $P_s(u)$ take $H$ except for line $j$. The two added
   coordinates of $u$ and its partner must participate in the
   compulsory form. Their determinant relative to the omitted
   pair is $d_j^2$ in modulus. Indeed subtract their expansions
   in the other pairs on the kernel, leaving the single $2\times2$
   block representing that quaternion. This includes $d_j=0$.
   The contribution is $\kappa d_j^2$ by positivity.
2. In $P_s(u,e)$ use all of $H$ and a positive microscopic line
   $e$, in the frame of Compression §3. Subtract the full
   $\tau H$ rows from the $u$ pair inside the word. Alternation
   leaves the word unchanged since all those $H$ rows are present.
   Now only $H$ can fill the kernel. The two-line identity in
   Compression §3 summed over positive $e$ gives exactly
   $\kappa\|g_i K\|^2$ for this representative $i$.
3. In the same $P_s(u,e)$ take $H$ except for line $j$, and one
   line of $h$ represented by $v$. Take $e$ positive again.
   There are just $2r$ coordinates available for the kernel,
   since $v,e$ and their partners annihilate it. The compulsory
   coefficient has modulus $\kappa d_j^2$. The other two pairs
   give exactly the same square on $v,e$ as in Compression §3.
   Summing over $e$ gives $\kappa d_j^2\|vK\|^2$. For each fixed
   $u,e$ the choices of $j,v$ give distinct output subsets,
   disjoint also from choice 2.

Square gives the signs in all three cases. All other summands are
nonnegative, so we can discard them in a lower bound. Summing over
the representative of each $f$ line and allowing a factor two per
partner sum gives (2) by (1). All expressions are defined as zero
when $B\Pi$ has deficient column rank, without choosing $\tau$ there.

## 3. Consequences for a whole positive pair

Put
$$
 U=\sum_{c>0}\|A_c(h,h)\|,\qquad
 U_d=\sum_{0<c\le d}\|A_c(h,h)\|.
$$
Then
$$
 \begin{aligned}
 [\kappa]&\le C,& [\kappa q\|hK\|^2]&\le C,\\
 [\kappa U^2]&\le C x^\eta,&
 [\kappa U]&\le C x^{\eta/2},&
 [\kappa U_d]&\le C d/q\qquad(0<d\le1/2).
 \end{aligned}                                                       \tag{3}
$$
The first line follows from Compression (2). For any $L,M$,
orthogonality on both sides, matrix Cauchy–Schwarz and the charge
relation give
$$
 \sum_{c>0}\|A_c(L,M)\|\le
 \sum_{c>0}k_c\|L E_c\|\|M E_c\|
 \le \min(\|LK\|\|M\|,\|L\|\|MK\|).
$$
Apply $h=t+g+\tau H$ at **one** endpoint only. We obtain
$$
 U\le\|t\|\|hK\|+\|gK\|\|h\|+\|\tau\|\|H\|\|hK\|.
$$
Square with factor three. The first term costs $C x^\eta$ after
integration with $\kappa$ by the pointwise norm of $t$. The other
two are rapid by (1)–(2). In particular the last term uses the
third subset choice, which prevents an unjustified product of
integrated bounds. Cauchy in $\kappa\,d\mu/\mathcal Z$ then gives
the first moment. Finally $1/k_c\le2d/\sqrt3$ for $0<c\le d\le1/2$,
so $U_d\le (2d/\sqrt3)\|hK\|^2$. This proves (3) with all kernel
and tie multiplicities retained.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
