# A sum of squared physical words equals a convolution of positive paired words

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use the massless microscopic law of
[first boxes §1](overlap_division_small_dec24.md) through
**fe33a5bdfa6ba7913b4be954349c0da54643b1df**.
The algebra is independent of the gauge coupling.
Use [words (1)–(4)](overlap_occupied_words_dec24.md),
blob **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**, and
[the quaternionic occupation law (1)](chiral_occupation_source_integral.md),
blob **dee919763e5ed617ab148b797c2ae71b0ec7711c**.
The latter supplies a positive polynomial on *whole* chiral
pairs. We also need arbitrary single slots, with coincident
or nonorthogonal rows at different physical resolutions.

## 1. Identity at fixed links

Let $I$ be a finite ordered list of labels, each with a
complex row $f_j$ of definite chirality $\sigma_j\in\{1,-1\}$.
In this note $J_{\rm spin}$ and $X$ are precisely those
in words (1). Use the two rows
$$
             f_{j,0}=f_j,\qquad f_{j,1}=\bar f_j J_{\rm spin}.
$$
The second row to the first coordinate of the standard
spin pair is the second coordinate. Both rows have the
same chirality. For a choice of one row per label and
any ordered sublist $A\subseteq I$ put
$$
 \begin{aligned}
 T_\epsilon(I)&=\left\langle\Omega_+,\,
       \prod_{\substack{j\in I\\\mathrm{word\ order}}}
                  (f_{j,\epsilon_j}X)\,\Psi\right\rangle,\\
 P(A)&=\left\langle\Omega_+,\,
       \prod_{\substack{j\in A\\\mathrm{pair\ order}}}
       \sigma_j(f_{j,0}X)(f_{j,1}X)\,\Psi\right\rangle .
 \end{aligned}
$$
The symbol $P(A)$ in this note is a scalar, with
$P(\varnothing)=p_0$. The factors of $\mathrm i$ for
physical centered **field** order have modulus one.
The sign displayed in $P$ is for **source** coefficients.
Keep the centered definition at every rank. Then
$$
 \boxed{\begin{aligned}
    P(A)&\ge0,\\
    \sum_{\substack{\epsilon\in\{0,1\}^{I}\\\mathrm{slot\ choices}}}
                  |T_\epsilon(I)|^2
       &=\sum_{\substack{A\subseteq I\\\mathrm{pair\ assignments}}}
                         P(A)P(I\setminus A).
 \end{aligned}}                                                       \tag{1}
$$
The two factors on the right are at the **same** original
gauge field. In particular this does not change the
weight to a two-field measure. No inverse appears.
For example with four arbitrary positive-chirality
rows on a minimal four-dimensional positive kernel,
the terms in (1) split as two pairs in each factor,
even though $P(\varnothing)=0$.

## 2. Paired orthonormal rows

Suppose first that the complete list of rows including
partners is orthonormal. Extend it by chiral pairs and
work in this frame, permissible by the covariance check
following words (1). The rank of $\Pi$ is $2m$. In
occupation law (1) use the isometry $W$ of its range and
let $S_+$ denote the set of plus lines. The two
creators on a plus line make
$a_2^\dagger(-a_1^\dagger)=a_1^\dagger a_2^\dagger$.
On a minus line $a_1a_2$ takes the ordered full pair to
minus the empty state. Distinct complete lines commute as
even words. It follows that $P(A)$ is the coefficient
of the occupied set $S_+\mathbin{\triangle} A$, zero
unless its size is $m$. The symbol $\triangle$ denotes
symmetric difference. When the size agrees the coefficient
is $\det_{\mathbb C} W_{S_+\triangle A}$ in paired row
and column order. This determinant is real nonnegative
by quaternionic singular value decomposition. It equals
the Moore determinant of the corresponding Gram matrix
in occupation law (1). For a single selected slot in
a line, the occupied set in the contributing minor has
one row on that line. On a plus line the creator fills
the complementary coordinate. On a minus line the
removal selects one occupied coordinate. Thus the $2^{|I|}$
choices enumerate all such row minors once, with their
absolute values, matching every other line to $S_+$.

To see the exact count introduce one scalar $s_j$ per
tested line and assign value zero to untested lines.
On each complex coordinate of a plus line use the
occupied factor one and the empty factor $s_j$. On
a minus line interchange these factors. For an untested
line only the reference occupation survives.
The polynomial summing over sets of $2m$ individual
complex rows, with weight $|\det_{\mathbb C}W_{\rm rows}|^2$
times these factors, is
$$
              \left(\sum_{\substack{A\subseteq I\\\mathrm{line\ sets}}}
                       P(A)\prod_{\substack{j\in A\\\mathrm{labels}}}
                                 s_j\right)^2 .                     \tag{2}
$$
Indeed first allow all empty factors to be positive
and all occupied factors nonnegative, constant on
the two coordinates of each line. Factor out all
empty factors. Complex Cauchy–Binet gives the
determinant of $W^\dagger$ times the diagonal
occupied-to-empty ratios times $W$. The paired
identity in occupation law (1) gives the positive
square root of this determinant. Each extracted
factor occurs twice in the complex list. Restore
them, then take the desired values by polynomial
continuity. Extract the coefficient using every
tested variable exactly once. On the complex
side precisely the singleton choices survive.
On the square side each label goes into exactly
one of the two factors. This proves (1), including
the case that all selected minors vanish.

## 3. Arbitrary rows

Stack the two rows for each label of each chirality
in paired order, obtaining matrices $F_\pm$ on the
respective input chiralities. Each matrix intertwines
the antiunitary symmetries. Choose one real $\alpha>0$
with $\alpha\max(\|F_+\|,\|F_-\|)<1$. Append one new
orthogonal line of matching chirality for every label.
In these auxiliary coordinates fill the plus lines
and leave the minus lines empty in **both** wedges.
Extend the row matrices horizontally to
$$
          \left(\alpha F_\pm,\quad
            (1-\alpha^2 F_\pm F_\pm^\dagger)^{1/2}\right).
$$
They still intertwine the antiunitaries by functional
calculus and have orthonormal rows. In the centered
word every new plus creator annihilates the filled
ket and every new minus removal annihilates the empty
ket. All centered letters anticommute, so every term
with a new slot vanishes. The new reference overlap
equals one on those added lines. Consequently the
new $T$ is $\alpha^{|I|}T$ and the new $P(A)$ is
$\alpha^{2|A|}P(A)$. Cancel $\alpha^{2|I|}$ in (1).
This enlargement is only a multilinear calculation.
In particular no extra field is integrated in the
gauge law. It proves (1) for repetitions, dependencies
and arbitrary gauge-dependent rows, with no loss in
the constants. The proof works also for a list
longer than the number of physical lines.

## 4. A norm after one physical gauge integration

Let $d\mu$ be the original unnormalized gauge product,
possibly extended by any probability kernel at fixed
links. Use $\mathcal Z=\int p_0\,d\mu$ and set
$$
            b(A)=\frac{\int P(A)\,d\mu}{\mathcal Z}.
$$
For bounded measurable rows this is finite at each
cutoff. The same conclusions hold whenever the
indicated integrals are finite. Denote by $\|\,\cdot\,\|_2$
the Euclidean norm over all singleton choices in (1).
The square-root inequality for sums of nonnegative
numbers, followed by Cauchy–Schwarz in $d\mu$, gives
$$
 \boxed{\displaystyle
   \frac{\int\|(T_\epsilon(I))_\epsilon\|_2\,d\mu}{\mathcal Z}
       \le\sum_{\substack{A\subseteq I\\\mathrm{pair\ assignments}}}
                 \sqrt{b(A)b(I\setminus A)}.}                       \tag{3}
$$
This controls total variation with any additional
gauge spectator bounded by one. More generally, for
a nonnegative multiplier $Y$ one can insert $Y$ into
each of the two integrals defining the corresponding
$b$'s on the right. No lower bound on $p_0(U)$ is
needed to do this.

There is a useful full-degree version. Take nonnegative
source radii $r_j$ on a finite list $J$ of chiral tags.
For the centered coefficients the following is a single
bound for the whole exterior series:
$$
 \frac1{\mathcal Z}\int
 \sum_{\substack{I\subseteq J\\\mathrm{words}}}
   \|(T_\epsilon(I))_\epsilon\|_2
       \prod_{\substack{j\in I\\\mathrm{tags}}} r_j\,d\mu
 \le\left(
 \sum_{\substack{A\subseteq J\\\mathrm{paired\ words}}}
           \sqrt{b(A)}\prod_{\substack{j\in A\\\mathrm{tags}}}
                             r_j\right)^2 .                        \tag{4}
$$
Sum (3) over $I$ and drop disjointness in the
nonnegative double sum. In particular if $b(A)\le K_d$
for $|A|=d$ and the sum of radii is at most $R$, the
right side is at most
$(\sum_{d\ge0\ \mathrm{degrees}}\sqrt{K_d}\,R^d/d!)^2$.
For general spin rows split each into its two
chiralities and give each its original radius,
discarding the restriction of at most one choice
per tag in this nonnegative estimate. Conversely
the paired coefficients themselves are among the
centered words, with the two rows ordered and with
their known signs. For a uniform fixed-degree
criterion it suffices to bound the positive pair
integrals if the row class is closed under chiral
projection and taking partners.

The identity has removed the conditional spectral
denominator, including on the exact kernel. It leaves
the positive **integrated** coefficients $b(A)$ to
be bounded for the actual physical family.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
