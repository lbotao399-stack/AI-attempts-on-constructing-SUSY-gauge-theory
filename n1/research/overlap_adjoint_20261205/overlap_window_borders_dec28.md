# Finite rank tests by exponential insertions on the common ket

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **b342ffdbf927e6e24399584b2c25411a37231ba0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Layers (1)–(3)](overlap_window_propagation_dec28.md)
  **cd02af70072da817d614abeb02d904c243aee2be**.
* [Plateau §§1–4](overlap_window_plateau_dec28.md)
  **4f9e816b1e0864bc6b1a4955998ab84e919fd760**.
* [Border §§1–2](overlap_window_border_dec25.md)
  **6ac72fe90d4434d84b809d33530672c738778188**.
* [Births §§1–2](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Square (1)–(2)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Birth §§1–2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Words (1)–(4)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Exterior §1](overlap_spectrum_exterior_dec25.md)
  **fb94676393851a3b4e089dc5dd2e883c0c5c85b0**.

## 1. A polynomial with an identity block

At one original draw let $\mathcal L$ denote the undivided
centered source coefficient, including the empty coefficient
$p_0$. Use the $X$ letters, partner map and order of Words and
Square. Put
$$
    Z_\sigma(f)=\sigma(f_0 X)(f_1 X),\qquad
    f_0=f,\quad f_1=\bar f J_{\rm spin}
$$
for one row of chirality $\sigma$, and use the lower-case
letter also for the two-row matrix of this complete line.
For stacks $F,E$ of $m$ complete lines each, of chiralities
$\sigma,-\sigma$ respectively, let $P(F,E)$ be the ordered
product of their signed $Z$'s **inside** the functional.

Choose further stacks $U,V$ of $l$ complete lines each with
the same respective chiralities. Write their lines $u_i,v_i$.
All rows can be chosen on the draw, including from actual
measured rows $B_s$, using one common history. For real numbers
$z_i$ put $\Lambda=\operatorname{diag}(z_i 1_2)$ and set
$$
    W=\sum_{i=1}^l z_i
       \left((u_{i,0}X)(v_{i,0}X)+(u_{i,1}X)(v_{i,1}X)\right).
$$
This is an insertion. There is no change of vacuum or division
by a partition function with $W$. The two terms on each line
commute and square to zero. Their product without $z_i$ is
$Z_\sigma(u_i) Z_{-\sigma}(v_i)$, including the minus sign
from the middle transposition.

On each draw let $R$ denote the $\sigma,-\sigma$ block of
$K C^{-1}$, where $K=D^{-1}-1$ on the complement of the kernel,
extended by zero on it. This notation agrees with Border §1.
For $r_\sigma=r_{-\sigma}=2k$ write $L_1,L_2$ for its two
paired kernel frames and $p'$ for its product over positive
heights. With empty frames this covers $p_0>0$ and $p'=p_0$.
Then
$$
 \boxed{\displaystyle
   \mathcal L(P(F,E)e^W)=p'\det_{\mathbb C}
     \begin{pmatrix}
       F R E^T & F R V^T\Lambda & F L_1\\
       U R E^T & 1+U R V^T\Lambda & U L_1\\
       (E L_2)^T & (V L_2)^T\Lambda & 0
     \end{pmatrix}\ \ge0.}                                        \tag{1}
$$
For unequal kernel dimensions the left side is zero, as it
is for $k>m+l$. No assumption of orthogonality or independence
of the rows is needed.

To prove the formula, order the $2l$ individual paired products
in $W$ as displayed, expanding $e^W$ as a product of one plus
each term. Choose any subset of $j$ coordinates. Moving their
first slots ahead of the $E$ slots and of earlier second slots
costs $(-1)^{j(j-1)/2}$. There are $n=2m+j$ slots per side,
with the original factor $(-1)^m$. Exterior §1 requires equal
kernel dimensions since every remaining match after saturation
must cross. For $2k\le n$, move the chosen $2k$ top slots on
each side to the end of its own list, with the two minor
permutation signs. Interchanging a whole top and the remaining
list costs no sign. The two tops supply $(-1)^k$ by Border §1.
The remaining cross Pfaffian has determinant sign
$(-1)^{(n-2k)(n-2k-1)/2}$. The sum of all four exponents
apart from the two minor permutations is even, also for odd $j$.
The same permutations occur on expansion of the last $2k$
rows and columns of the determinant. Their block interchange
costs $(-1)^{4k^2}=1$. This uses the top formula for arbitrary
individual slots by multilinearity of the two alternating
kernel volumes. When $2k>n$ the selected determinant is zero.

Finally in (1) choose the diagonal ones of the middle block
on the complementary coordinates. Their minor sign is positive
because they remove identical row and column index sets.
The remaining columns supply exactly the product of the selected
$z_i$, counted twice when both coordinates occur. This proves
(1) term by term. The whole matrix is quaternionic by pairing
as in Border, since the real weights are constant on each line.
Quaternionic singular value decomposition makes its complex
determinant nonnegative. Individual monomials with one coordinate
on a line need no sign restriction.

## 2. Removing finitely many rows of transport

On the invertible set write $M=U R V^T\Lambda$.
Consider a rectangle of fine sites $P,Q$ with the respective
chiralities, keeping every color and both spin coordinates.
In this section the use of $P$ as a projection has no arguments.
Let $T=q P R Q$. Write $\Pi_Q$ for the orthogonal projection
on the row space of $URQ$, so $URQ(1-\Pi_Q)=0$ in the
$Q$ coordinates. For one $u_i$ this has complex rank at
most two. Let $f,e$ run over the coordinate lines in $P,Q$.
For $\gamma>0$ we have
$$
 \boxed{\displaystyle
  {\bf1}_{\{\det(1+M)\ge\gamma\}}
       \|T(1-\Pi_Q)\|_2^2
     \le \frac{2q^2}{\gamma\,p_0}
          \sum_{f,e}\mathcal L(P(f,e)e^W).}                        \tag{2}
$$
On the indicated event the Schur complement in (1) gives
$\det(1+M)$ times the complex determinant of the two-by-two
coordinate block of
$$
           P R Q-P R V^T\Lambda(1+M)^{-1}U R Q .
$$
For a quaternionic line block its determinant is half the
sum of squared moduli of its four entries. Right projection
kills the correction and contracts the Hilbert–Schmidt norm.
The right side of (2) is nonnegative off the event as well.
This proves the bound. If $\Pi_Q$ is enlarged, the left side
only decreases. The same reasoning permits nonnegative scalar
weights on individual $P$ lines, multiplying their squared
row norms. In particular the projection can be common to many
different choices of $W$ with the same containing row space.

A second useful estimate uses **no exponential**. For single
lines $u,v$, put $b=u R v^T$, $|b|_{\mathbb H}^2=\det b$.
Let $I,J$ be any further two position sets with the respective
chiralities and $B=q I R J$. If $\Pi_J$ contains the row space
of $u R J$ then
$$
 \boxed{\displaystyle
       |b|_{\mathbb H}^2\|B(1-\Pi_J)\|_2^2
           \le\frac{2q^2}{p_0}\sum_{f\in I,e\in J}
                    \mathcal L(P((f,u),(e,v))).}                   \tag{3}
$$
Use the lower block $b$ in place of $1+M$ in the same
calculation. If $b$ is singular it is zero, and positivity
suffices. One may sum (3) over fixed bases of lines. In using
a real or quaternionic linear combination on the left one pays
the squared coefficient norms by Cauchy–Schwarz, with the
projection enlarged to include all corresponding rows.

The divisions by $p_0$ in (2)–(3) are inside the invertible set.
After integration with $\mathbb P_0$ their right sides are
bounded by the **unrestricted** positive integrals with the
single original denominator. In (2) this last step uses the
saturated border in (1), even for a test for which the unperturbed
two lines alone have no such reading on that stratum.

## 3. A test on unrestricted marked coefficients

Use the geometry $P,I,J,Q$ of Layers §2. We now take all
coordinates on each site set, specifying the chirality of a
row separately. Fix the sign $\sigma$ on $P$ and its opposite
on $Q$. Use $q=q_N$ of Births. Let $\langle\cdot\rangle$ mean
the integral of $\mathcal L$ against the unweighted gauge and
history law divided by the original $\mathcal Z$. The following
data can vary with the cutoff.

* Cover $P$ with a finite list of weights $f_D\ge0$ of sum at
  least one there. Likewise take $g\ge1$ on $Q$. All weights,
  also those on larger supports, are nonnegative. Sums
  involving $f_D,g$ below use all sites in their supports.
* Use a choice of $l$ auxiliary line pairs and coefficients as in
  §1 at each $D$, independent of the individual coordinate lines
  of $P,Q$ being summed. Extra averages over such choices are
  allowed, with common majorants as follows.
* For each $i,j$ let $\mathcal A_{ij}$ be a finite list of pairs
  of complete lines $(u,v)$ such that uniformly over $D$ and all
  extra choices,
  $$
        |u_i R v_j^T|_{\mathbb H}^2
            \le C \max_{(u,v)\in\mathcal A_{ij}}
                             |u R v^T|_{\mathbb H}^2 .
  $$
  The lines on the list may depend on the draw. Include all
  $u_i$ in the span of a common finite list of lines (their
  partners included). Use bounds $|z_j|\le b_j$. Take positive
  numbers $t_i$. All list sizes, ranks and $l$ are bounded
  independently of $N$ at a fixed choice of physical scales.
  One example uses all three color choices at each measured
  site pair and pays the fixed matrix dimension for normalized
  linear combinations.

Define
$$
 \begin{aligned}
    \mathcal A
       &=q^2\sum_D\sum_{a,e} f_D(x_a)g(x_e)
                   \left\langle P(a,e)\exp W_D\right\rangle ,\\
    \mathcal B_{ij}
       &=q^2\sum_{(u,v)\in\mathcal A_{ij}}
            \sum_{(I',J')=(I,J),(J,I)}
             \ \sum_{a\in I',e\in J'}
                    \left\langle P((a,u),(e,v))\right\rangle .
 \end{aligned}                                                       \tag{4}
$$
Here $a,e$ are coordinate lines of the respective chiralities,
$x_a,x_e$ their positions. The first sum includes any normalized
averages specified above. In the second sum larger nonnegative
smooth majorants of the two site indicators are permitted.

For $l\ge1$ let $G$ be the event that for some $i,j$ and some
pair of its list,
$$
      (t_i/t_j)b_j |u R v^T|_{\mathbb H}>
                       1/(8l^2\sqrt C).
$$
Take $C\ge1$. Off $G$ the similarity of $M_D$ by the diagonal
with entries $t_i 1_2$ has norm at most $1/(8l)$ by row and
column sums of block norms. Hence
$\det(1+M_D)\ge(1-1/(8l))^{2l}\ge1/2$ by the singular values
of the similar matrix and positivity. For $l=0$ use the empty
event. This construction avoids choosing a basis in a spectral
space or dividing by a small determinant.

Take the projections in (2)–(3) using the common span of all
listed first rows including the pairs of $\mathcal A_{ij}$.
There is a finite budget $m$ for these projections, adding
the two budgets on the pair of layers. The tail after removing
$m$ singular directions is bounded by the squared residual
of any such projection by best low rank approximation.
On the intervening layers the block of the other chirality
equals the negative transpose with the sets reversed, since
$KC^{-1}$ is skew. Right multiplication by the charge matrix
does not change singular values on whole chiral site spaces.
Consequently for $T$ from $P$ to $Q$ with the specified row
and column restrictions, and $B$ on the two full layers,
in the notation of Layers,
$$
 \begin{aligned}
   \mathbb E_0[{\bf1}_{G^c}e_m(T)]&\le4\mathcal A,\\
   \mathbb E_0[{\bf1}_{G}e_m(B)]&\le128l^4 C
             \sum_{i,j}(t_i/t_j)^2 b_j^2 \mathcal B_{ij}.
 \end{aligned}                                                       \tag{5}
$$
The first estimate applies (2) and the covering inequality,
then integrates. The second applies (3) on the union defining
$G$, with the two sets in both orders. No product of vacuum
means is involved.

Thus to prove Plateau (1) it suffices, separately for each
sign and each separated rectangle, to make the two right sides
of (5) arbitrarily small in cutoff limit superior. Budgets in
this procedure can be as large as needed after fixing the
requested error. Layers (1) is used at fixed budget first.
This is a criterion in terms of unfiltered physical insertions,
with the field variables and the undivided coefficients
specified in (1) and (4).

## 4. Two different resolutions on each auxiliary pair

Here is one choice for use with (5). At fixed $l$ take integers
$q_1\to\infty$, $q_{i+1}=12q_i$, $s_i=6q_i$ in the hierarchy
$a_h=(n_0 L^h)^{-1}$. Put
$$
      R_i=a_{q_i},\quad r_i=a_{s_i},\quad
      t_i=R_i^3,\qquad b_i=C_l r_i^3 .
$$
Here $R_i$ denotes a length. The key order is
$R_i\gg r_i\gg R_{i+1}$. Use normalized measured rows
$a_h^{-3/2}B_h$ at levels $q_i,s_i$, respectively,
with the Birth good mask on both sites of **every**
majorizing line pair. Require a common physical position
in $P$ or its fixed small enlargement still separated from
$I,J$, with the sites of the pair within a bounded number
of cells of this position in their respective resolutions.
Keep the neighbor bounds, line multiplicity per site pair
and comparison constant $C$ of §3 uniform in $q_1,N$.
Additional masks and norm-one color and spin changes on
the tested rows can be included using the comparison.
There are at most $C_{l,d}\min(R_i,r_j)^{-4}$ site pairs
for $\mathcal A_{ij}$. In fact the finer cell determines a
bounded number of coarser neighbors. Count the finer cells
over the fixed period and include all color lines.

Suppose each such pair has its contribution to $\mathcal B_{ij}$
bounded in cutoff limit superior by
$$
        C_{l,d,\Delta}\max(R_i,r_j)^{-6}
                        (R_i r_j)^{-1/5}.                          \tag{6}
$$
Then the second line of (5) tends to zero as $q_1\to\infty$.
For $i\le j$ the summand with its weight costs at most
$C' r_j^{2-1/5}R_j^{-6-1/5}$ by $R_i\ge R_j$.
For $i>j$ it costs at most
$C'R_i^{2-1/5}R_j^{-6} r_j^{-1/5}$.
Both exponents after substitution are positive.
In particular the allowance in (6) can cover a power of a
logarithm or a small loss per transfer step.

This last calculation is conditional on (6). Even with this
bound the first quantity $\mathcal A$ needs a separate estimate.
One would need repeated suppression of a charged reading under
the same insertions whose signed mixed terms occur in (1).
Smallness of an averaged shift in an unweighted vacuum would
not suffice. There is no status change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
