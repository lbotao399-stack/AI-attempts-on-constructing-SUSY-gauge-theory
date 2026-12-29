# From true spectral projections to the strong bare plaquettes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. Geometry at the microscopic level

Use [Threshold (1)–(2)](threshold.md), the constant interval of
[Interval §1](../overlap_adjoint_20261205/overlap_window_interval_dec28.md)
and the actual bare flags of
[Startup §§1,3](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md).
Write
$$
     y=y_N,\quad S_y=e^{(\log\log y)^2},\quad t=y^{-1/2}S_y,\quad
     b_N=\lceil(\log y)^2\rceil,\qquad a=a_N.
$$
Use graph balls in lattice units, with a lift when taking a gradient.
Let $R\to\infty$, $R\le b_N/100$. Take a unit vector $v$ of one
chirality anywhere in the true low subspace $|D|\le c_0$, with
$R c_0=o(1)$. This includes the physical window $c_0=a B$ at fixed
$B$ and all its lower windows, with any rank and the kernel. Suppose
at a site $z$ that
$$
 \|1_{B_R(z)^c}v\|_2=o(1).                                           \tag{1}
$$
Use $\chi=1$ on $B_{2R}(z)$, decreasing linearly to zero by $3R$,
and $w=\chi v$. Require **one** of the following two tests.

1. The maximum fundamental chord on faces meeting $B_{5R}(z)$
   tends to zero.
2. $\|w\|_\infty=o(\|w\|_4)$.

The second test allows strong isolated defects in the ball.
Neither test imposes a cap beyond the original admissibility
condition outside the ball. All rates may tend to zero arbitrarily
slowly. Use tests on both spinors when considering two chiralities,
with a common $R,z$. Alternatively use the direct weighted test
$\|R_\rho w\|_2=o(\|w\|_4)$ for either spinor.

**Conclusion.** Let $\mathcal P$ be the faces meeting $B_{5R}(z)$
with $r_p\ge8t$. Then
$$
 \liminf\sum_{p\in\mathcal P} E_p\ \ge\
 \begin{cases}
      64\pi^2/81&\text{one chirality},\\
     128\pi^2/81&\text{both chiralities}.
 \end{cases}                                                        \tag{2}
$$
This tests the true singular subspace. In particular (1) can hold
for a combination of vectors from different heights.

To prove it, normality gives $\|Dv\|_2\le c_0$. For the commutator
with $\chi$ on inputs in $B_R$ use the exponential tail of $D$
in [Overlap §2](overlap.md). On all other inputs use the Lipschitz
factor $C/R$ and the uniform first moment, in row and column sums.
Thus as in
[Localization §1](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-actual-localized-low-vector-curvature-obstruction-and-prefix-energy-dec29.md),
$$
 \|Dw\|_2\le c_0+C e^{-cR}+C R^{-1}\|1_{B_R^c}v\|_2=o(1/R),
 \qquad h=\|w\|_4\ge c/R .
$$
The last bound follows from Hölder on the support and (1).
The discarded anchored face term in Threshold (1) is at most
$48t\|w\|_2^2=o(h^2)$ because $tR^2\to0$. Faces outside the
$5R$ ball contribute $O(e^{-c'R})$ to $R_\rho$ on the support.

It suffices to work on subsequences of bounded action in $\mathcal P$.
There the sum of **all** $r_p^2$ meeting $B_{5R}$ is bounded, since
the additional cost is $O(t^2 R^4)$. For test 1 the local chord
four-norm is then $o(1)$. Convolving with the exponential distance
kernel and using Hölder with $w$ gives $o(h)$ in two-norm.
For test 2 use the bounded local chord two-norm and the small
supremum of $w$. The convolution bounds have constants independent
of side by comparison with the summable lifted kernel, with six
face types. This proves (2) by Threshold.

## 2. Locating a genuine flag group

For $j=1,2$ put
$$
            S_j=j\,62\pi^2/81,\qquad b_j^*=17j/8 .
$$
The strict gap between $S_j$ and (2) allows fixed thresholds.
All vertices of the faces in $\mathcal P$ are actual flags.
For large $N$ these faces, when present, belong to **one** of the
original groups formed by overlapping radius-$C b_N$ halos in
Startup §3. Indeed their vertices have mutual distances at most
$10R+4$, within that overlap distance. A larger fixed $C$ is
already allowed in Startup, or decrease the fixed upper fraction
in the choice of $R$. This is prior to any further merging of
decorated supports.

Define $I_y^{(j)}$ at a site $y$ to equal one if it is an assigned
flag whose original group has
$\sum_{p\ {\rm in\ group},\ r_p\ge8t} E_p\ge S_j$.
Count each positive failed face once. Otherwise put zero. Use
$$
     H_j(x)=\min\left(1,\sum_{|z'|_1\le b_N} I_{x+z'}^{(j)}\right).
                                                                    \tag{3}
$$
By (2) the applicable $H_j$ is one throughout $B_R(z)$ eventually.
In particular $\langle v,H_j v\rangle=1-o(1)$. This conclusion
is uniform over the centers, heights and vectors for any common
sequences of upper bounds on the small quantities. Otherwise
choose a violating example at each cutoff of a subsequence and
repeat the deterministic proof.

For a whole height $c$ let $E_{c,\sigma}$ be its chiral projection
and put
$$
       d_c^{(j)}=\tfrac12\sum_{\sigma=\pm}
                        {\rm Tr}(E_{c,\sigma} H_j).
$$
If $v$ belongs to the sum of the spaces of a set $C$ of at most
$M$ heights, positivity gives $\sum_{c\in C}d_c^{(j)}\ge(1-o(1))/2$.
Thus some participating height has $d_c^{(j)}\ge1/(4M)$ for
large $N$. No individual eigenbasis with a prescribed concentration
profile is needed. In the two-chirality case just one of the two
vectors needs to be in the specified sum. The other only supplies
the second energy estimate on the same face set.

These sites are used as **weights inside the original positive
source** in [Marked](marked.md). A small probability under the
vacuum law alone would lose the saturated sectors.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
