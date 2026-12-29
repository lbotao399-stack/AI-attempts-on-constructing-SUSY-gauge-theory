# A common disk for the original Pfaffian and the entire retained output

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2, adjoint overlap.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input e66fb8616ac367260cff3679c71cb8546f0efd82](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

## 1. The measure and the extra pairs

Use [Interval §1](../overlap_window_interval_dec28.md),
[Common (1)–(3)](../overlap_schedule_common_dec26.md) and
[Variation §§1–4](../overlap_joint_schedule_variation_dec26.md),
including the assumptions there on
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16, 48 and 118–120, in particular Proposition 118.6 and
Lemma 118.7, pp. 954–955. Fix the selected period $d$ and
retained level $s$ in the initial part of a constant plateau.
Vary its end $N$ as in Interval. The gauge field has periodic
links with the actual smooth collar and Wilson factor. Use the
fitted massless half-overlap $D$ for one adjoint Majorana field,
four antiperiodic spin seams, positive exponent, original orientation,
zero angle and trivial imposed center. All constants below may
depend on the fixed data through $s$, the plateau and $d$.

Use the bracket of [Probe](../overlap_window_probe_dec28.md),
$$
                  [Y]=\mathcal Z^{-1}\int Y\,d\mu,\qquad [p_0]=1 ,
$$
before the Pfaffian, with the conditional history on those very
links and one original divisor. Keep the entire ordered exterior
output on $B=B_{s,N}$. Write $P_s(A)$ for
[Retained (1)](../overlap_division_retained_dec24.md), with
every subset of complete output lines summed. Here $A$ is a
subset of the microscopic site, chirality and color lines, one
ordered spin pair per line, each used at most once. For $z\ge0$
set
$$
             P_s(z)=\sum_{\substack{A\\\mathrm{line\ sets}}}
                                 z^{|A|}P_s(A).
$$
In this note the argument distinguishes a scalar weight from a
line set. Every term is nonnegative by
[Square (1)](../overlap_division_square_dec24.md).
With $a=a_N$ and $x_N$ as in Interval take
$$
                    \rho=a^2\exp(-\sqrt{x_N}).
$$
Then
$$
 \begin{aligned}
 [P_s(\rho)]&\le C,\\
 [P_s(\rho)-P_s(0)]&\le C(1+N)^C
                     \big(\exp(-2\sqrt{x_N})+a^{1-\varepsilon}\big),
                      \qquad \varepsilon=10^{-9}.                 \tag{1}
 \end{aligned}
$$
In particular $1\le [p_z]\le1+[P_s(\rho)-P_s(0)]$ for
$0\le z\le\rho$, where $p_z$ is the original Pfaffian for
$D_z=z+(1-z)D$. Indeed [Words (4)](../overlap_occupied_words_dec24.md)
with its [bra correction](../overlap_occupied_words_erratum_dec28.md)
identifies the empty output with the insertion of the signed
spin pairs, with common coefficient $z$. The unmarked part of
(1) is Variation §4. We prove the estimate for all the other
degrees simultaneously. A fixed-degree estimate with an unspecified
constant depending on the degree would not imply (1).

## 2. Keeping the second occurrence at a scalar extraction

Write $F_j$ for the color sum at one site and chirality in
[Sites §1](../overlap_division_sites_dec24.md). Give this same
operator three separate commuting square-zero labels, each of
radius $\rho$, at every site of every chirality. The raw factors
are $1+z_j F_j$ on the left of the entire occupied state. When
the positive weights are summed, the coefficient for $l$ distinct
colors at one site and chirality is multiplied by
$l!\binom3l$ relative to the exponential. It is at least one for
$0\le l\le3$. This follows by expanding $F_j^l$ since a repeated
line vanishes. Complete lines commute. Apply the complete-line
row at $s$ **after** integrating each such coefficient. All
these values are nonnegative, also with coincident input and output
rows. Thus the sum of the absolute integrated coefficients with
at least one label at these radii dominates
$[P_s(\rho)-P_s(0)]$. The color sum is used throughout the
integration, as required for a singlet.

Here are details of uniformity in the number of labels. Use
[Local §§1–2](../overlap_division_local_dec24.md) and the
changing-order bound Variation §2 (3). Keep its input exponent
two in the cost $U_i$ of entries carrying a specified label $i$
and exponent one in the hit $D_{\rm hit}$ at a specified site.
To avoid confusion, $D_{\rm hit}$ denotes the hit called $D$
in Local, not the half-overlap. Use the unchanged radii.
A scalar already extracted is stored outside the next operation.
Let $U_i^{(2)}$ count only entries with at least two labels,
one of them $i$. Put $M=M_{k,N}=a_k/a$ at level $k$. Below,
$P_N$ can increase by fixed polynomial factors in $1+N$,
independent of the number of labels. In particular it covers
the first slot weight squared, the cover ball volumes and the
scale polynomials of [Step (4)](../overlap_schedule_step_dec26.md)
on this plateau. On a step of ratio $L$ we have
$$
 \begin{aligned}
 U'_i &\le L^{-3+\varepsilon}U_i ,\\
 (U_i^{(2)})' &\le L^{-3+\varepsilon}U_i^{(2)}
                             + P_N U_i D_{\rm hit}.                 \tag{2}
 \end{aligned}
$$
Primes include the scalar **newly** extracted on this step.
The bounds require the small hit of Variation §2, verified below.
For the second inequality, a single input occurrence must
already carry at least two labels, and the one-occurrence bound
of that section applies with its original cover reserve.
With at least two occurrences root the two connected sums and
the restoration at the unique factor carrying $i$. The
undistinguished factors use the actual hit, so their bound
from the geometric sum in the proof of Variation (3) is
$$
         p_k U_i\sum_{\substack{j\ge1\\
                    \mathrm{additional\ occurrences}}}
                   (p_k D_{\rm hit})^j
                    \le 2 p_k^2 U_i D_{\rm hit}.
$$
Here $p_k$ denotes that step's scale polynomial. This is before
collection by label sets. The absolute coefficient norm is
submultiplicative, and intersecting label sets give zero. Neither
a choice of a second distinguished label nor a factorial is
required. The single and multiple occurrence estimates apply
also to the raw first step by Variation §2, adding the third raw
list on the left of the two existing lists as in Sites §2.
Treat the raw occurrences separately before
joining them. Their initial $U_i$ costs at most $C h_N^2\rho$
and $U_i^{(2)}=0$ there. Equivalently the product of the raw
factors is their exponential since each label squares to zero.
The fixed-ratio constants for the raw bilinear and the
two tree sums are independent of the total number of raw
occurrences. This uses the hit estimate from Local, not the
fixed-count bound on distances in Variation §3.

## 3. Closing the hit and summing the scalar

With $\lambda=3-\varepsilon$, (2) gives
$U_i\le C h_N^2\rho M^{-\lambda}$. Every increment contains
the iterated parent of each of its labels. For a support of
cover cost $n$ meeting a given site, all such parents lie within
distance $C(1+b_k)(1+n)$ of the site in level-$k$ units, by
the connected cover in Local. The number of original labels
whose parent lies there is at most
$C(1+b_k)^4(1+n)^4 M^4$, including the six copies per site.
Thus the spare factor $e^{-n}$ from $U_i$ to the hit gives
$$
                 D_{\rm hit}\le P_N \rho M^{4-\lambda}.             \tag{3}
$$
This count works also with winding supports. No increasing
volume is used beyond the displayed factor $M^4$. Since
$1\le M\le a_s/a$, the right side is at most
$P_N a^{1-\varepsilon}$. For all sufficiently large candidates
it is below $x_N^{-\varepsilon/2}$, the threshold in Variation
§2, and $p_k D_{\rm hit}\le1/2$. At input this holds by the
raw costs. Induction proves the bounds through $s$.
This replaces the fixed-count shortcut in Variation §3.

Every marked scalar has at least two labels by the charge-two
rule of Local. Sum the second line of (2) over steps for one
$i$, retaining all new scalars. The homogeneous multiplier is at
most $3^{-\lambda}<1$, and the forcing at $M$ is bounded by
$P_N\rho^2 M^{4-2\lambda}$. The consecutive $M$ grow by at least
three and $4-2\lambda<0$. Hence the total scalar cost per label
is at most $P_N\rho^2$. The cost of all remaining increments
at $s$ per label is at most $P_N\rho M_{s,N}^{-\lambda}$.
Summing now over $6(d/a)^4$ labels gives total marked cost
$$
       P_N\big(a^{-4}\rho^2+a^{-4}\rho M_{s,N}^{-\lambda}\big)
        \le P_N\big(\exp(-2\sqrt{x_N})+a^{1-\varepsilon}\big).       \tag{4}
$$
All products of disconnected scalar terms are included by
exponentiation. In the final exponential and packing at fixed
$s,d$, a nonempty label requires at least one marked entry or
scalar. Dropping disjointness for an upper bound, its sum costs
at most $\exp(C_s V_s)$ times the exponential of (4) minus
one, with the subtraction inside the marked factor. Here
$V_s$ is the fixed volume in sites. This is exactly the final
absolute evaluation of Variation §4 with its fixed row
$2^{3V_s}$ and bounded unmarked $e^{u_s}/\mathcal Z$.
This proves (1) with no absolute gauge integral of individual
signed expansion terms before the paired evaluation.

## 4. Per-mass control of the retained ket

At weight $z$ let $\mathcal W_s(z)$ denote the retained ket
after the insertion $e^{-z X^T C X/2}$ of Words (4), with
the **original** $B$ arguments and without the source factor
$\sqrt{1-z}$. For a complete microscopic line set $A$, its
coefficient ket in the expansion has norm $P_s(A)$.
Indeed extract degree two on every label of $A$ in
[Variation (1)](../overlap_division_variation_dec24.md),
keeping unit strength on every output. Both positive factors
must contain every line of $A$. This gives precisely $P_s(A)^2$
for the squared norm. Taking the triangle inequality at fixed
links gives
$$
   \sup_{|z|\le\rho}\|\mathcal W_s(z)-\mathcal W_s(0)\|
                        \le P_s(\rho)-P_s(0).                       \tag{5}
$$
Thus every mass in this disk can be used individually for the
uncut retained ket. This conclusion alone gives no sharp result
for a projected composite. The next step treats all its ordinary
arguments, including the measured ones, without a spatial
assumption on their spectral projections.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
