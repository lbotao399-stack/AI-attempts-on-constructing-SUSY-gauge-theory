# Physical overlap hierarchy in the local frame, at one common sea mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, C18, D01, D02, D04, D10 and E10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the measure and rows](overlap_slice_target_dec23.md)
and [projection (1)–(5)](overlap_slice_projection_dec23.md)
through **164b1fb9ae7f0c857ebc8f96b9329d2a4b8ff486**.

## 1. The entire signed-order calculation

Let each label use one of the four covectors independently,
including several labels on a common support. Use the original
$a^{-1/2} v_i^T D_m\lambda$ and $a^{1/2} v_j^T\lambda$ with
equation sources $\xi$ before ordinary sources $\eta$, both
on the left. Use the subtraction in [thermal series §1](overlap_thermal_rows_series_dec23.md),
blob **3c1964e0d8b837825adc51bc7390bbe08e24f34f**, and keep
the undivided polynomial $Z$ at the links. In particular
its empty coefficient is $p_m$. Below $G_{ij}$ is the
entry of projection §3 at the **species** of rows $i,j$.
Set
$$
         M^*_{ij}=G_{ij}\int f_i(X)^T C^{-1} f_j(X)\,d^4X .
$$
Use the absolute exterior coefficient norm $\|\cdot\|_r$
with nonnegative label radii of sum at most $R$.
For all allowed ambient sides on the target lift,
$$
 \boxed{\displaystyle
  \frac1{Z_m}\int \|Z-p_m\exp(\xi^T M^*\eta)\|_r\,d\mu_\beta
      \le C_R\beta^{-1/120},\qquad a\beta^{-1/40}\le m\le1.}        \tag{1}
$$
In particular the **same** mass $m=a\beta^{-1/40}$ gives
$m/a\to0$ in the actual measure, equation and normalized
polynomial. No valence change is used.

For positive $m$ the three upper blocks of the source
exponent after division by $p_m$ are exactly
$$
         0,\qquad M_{ij}=v_i^T C^{-1}v_j,\qquad
         B_{ij}=a v_i^T D_m^{-1} C^{-1} v_j .                        \tag{2}
$$
This is the original Gaussian identity at fixed links,
with neither a projection nor an auxiliary field. Off
$\mathcal B$, projection (5) gives $|M_{ij}-M^*_{ij}|
\le C\delta$ for $\delta=\beta^{-1/60}$. By projection (3)
and normality,
$$
 |B_{ij}|\le C[(a/m)\delta^2+a/t]\le C'\beta^{-1/120},
                 \qquad t=\beta^{-1/10}.                            \tag{3}
$$
Indeed apply the low projection to the complex conjugate
of the first column and to $C^{-1}$ times the second.
On its complement the singular value of $D_m$ is at least
$t$. Subdivision into arbitrary disjoint singular bands
preserves the estimate for the sum of absolute contributions
by orthogonal Cauchy–Schwarz on each side of $t$. This
includes the kernel term with coefficient $a/m$. For
the two exponentials, sum the entries with the products
of the radii and telescope the exponential series. This proves
(1) on the good set.

The bound $C\sqrt\beta$ on each row on **all** fields
makes a direct absolute estimate of the exponential
too costly for (1) of projection. Instead keep the skew
determinant of each ordered subset. For $b$ labels with
even $b$, the coefficient is a Pfaffian on their $b$
columns in two copies of the full one-particle space,
one for each type. The skew block map there has norm
at most $2+a/m$ by (2). If the columns are dependent
the coefficient vanishes. Otherwise use an orthonormal
basis of their span, factoring out the determinant of
their coordinate matrix by Pfaffian congruence. Hadamard
bounds this determinant by the product of their norms.
The restricted skew matrix has norm at most $2+a/m$,
so its Pfaffian has modulus at most $(2+a/m)^{b/2}$.
Thus
$$
    \|Z/p_m\|_r\le
      \sum_{b\ge0\ {\rm degrees}}
         \frac{[C R\sqrt{\beta(2+a/m)}]^b}{b!}
              \le \exp(C_R\beta^{41/80}) .                          \tag{4}
$$
Transpose on the left in a bilinear form preserves this
norm estimate. The comparison series costs at most
$e^{C R^2}$. By projection (1), $a^{1/3}\beta^2$ times
(4) decays faster than every inverse power of $\beta$,
since $\log(1/a)/\beta\to\pi^2/3$. This proves (1)
including the fourth and higher degrees. The same proof
controls the pointwise supremum over lists and radii
before integration since the event is simultaneous.
For measurability take a countable dense subset of the
admissible arrays of profile samples and contact integrals
at each fixed finite count, then exhaust the counts.

## 2. Balanced terms under the exactly massless action

At every $0\le m\le1$, restrict the left side of (1) to
equal equation and ordinary counts. It is at most
$C_R\beta^{-1/60}$. Indeed on these degrees
$Z=p_m\exp(\xi^T M\eta)$ by (2), first for positive $m$
and then by continuity of the **undivided** expression
at $m=0$. This is zero at a vacuum zero, including the
constant term. Use projection (5) off $\mathcal B$ and
the argument of (4) with lower-right block zero on
$\mathcal B$. It costs only $\exp(C_R\sqrt\beta)$.
More equations than ordinary rows, or an odd excess, give
zero identically. With precisely two excess ordinary rows
of a single chirality in each surviving pairing at $m=0$,
the integrated norm of those terms is at most $C_R a$
by [massless contacts §3](overlap_massless_contacts_dec23.md),
blob **e4ec80a29720579bc15ec8e1d0825f5acca1f28f**.
In detail $D^{-1}-1$ interchanges chirality off the
kernel, so only $a v_i^T C^{-1}v_j$ remains. At a vacuum
zero the quartet multiplicity prevents saturation by the
two tags. Bound the remaining mixed Pfaffians as just
proved. The extra pair costs $C a$ off the bad set and
$C a\beta$ on it, with pair weights summing to at most
$R^2$. The argument uses no lower bound on an individual
positive singular value of $D$.

## 3. All ordinary degrees at zero mass and a shrinking interval

Write $w=a\beta^{-1/40}$. At $m=0$ retain the original
mixed exponential and replace each ordinary covector
**only in the ordinary factor** by $v_i^T\Pi_w$ with
$\Pi_w=\mathbf1_{[0,w]}(|D|)$. Write $Z_{\rm low}$ for
that undivided polynomial and $D^+$ for the inverse off
the kernel extended by zero. Exactly,
$$
 Z=\exp(\eta^T B_{\rm high}\eta/2)Z_{\rm low},\qquad
 (B_{\rm high})_{ij}=a v_i^T(1-\Pi_w)D^+ C^{-1}v_j .                 \tag{5}
$$
Indeed use a common auxiliary positive mass in the two
polynomials holding the projections fixed. Normality and
$\Pi_w^T C=C\Pi_w$ remove the double projection as in
[bands (5)](overlap_massless_bands_dec23.md),
blob **d34c39fc06bb4bc054ff3b1452b2b24b7c8a3a63**.
Take the mass to zero before performing the gauge
integration. In particular the first potentially nonzero
ordinary coefficient on each kernel stratum is retained.
The projected factor still contains the original vacuum.
Off $\mathcal B$ the high block satisfies (3) with $w$
in place of $m$, also in absolute variation on subbands.

For any coefficient series $F$ put
$\mathcal N(F)=Z_0^{-1}\int\|F\|_r\,d\mu_\beta$. On
$aN\le\beta^{1/3}$,
$$
 \boxed{\displaystyle
 \mathcal N(Z-Z_{\rm low})
  \le C_R\beta^{-1/120}
           \min\{\mathcal N(Z),\mathcal N(Z_{\rm low})\}
                        +e^{-c n^4\delta^4}.}                      \tag{6}
$$
Use (5) and its inverse on the good set. On $\mathcal B$
the ordinary factors of both series at degree $2k$ cost
at most $(Ca\beta)^k p_{\beta^{-1}}\beta^k$ per coefficient.
Indeed [the singular-slot product (5)](overlap_sewing_words_dec20.md)
bounds the undivided minor of unit rows by the product of
the square roots of all but the first $2k$ increasing
singular values. The matrix $D_{\beta^{-1}}$ restores
each omitted slot with singular value at least $\beta^{-1}$
and increases the others. Each physical pair costs at
most $Ca\beta$ including the two row norms. Sum with
$R^{2k}/(2k)!$. The mixed factor costs at most $e^{C_R\sqrt\beta}$
by the Pfaffian estimate. Projection (2) absorbs both costs,
even at a field with no vacuum weight.

With just two ordinary rows the absolute high error is
bounded by $C\beta^{-1/120}$ for **all** ambient periods.
Indeed the difference coefficient is $p_0(B_{\rm high})_{ij}$.
Everywhere $|(B_{\rm high})_{ij}|\le C\beta a/w$, also
with the sum over subbands. Use projection (1) and (3).
This argument with the mixed exponential also works with
any number of mixed pairs and exactly two excess ordinary
tags by the same bound on that exponential as in §2.

In (6) the error is relative. This does not bound the
remaining opposite-chirality low integral or the quartic
saturation integral in vacuum units. Positive mass in (1)
cannot be dropped by continuity after taking a cutoff limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
