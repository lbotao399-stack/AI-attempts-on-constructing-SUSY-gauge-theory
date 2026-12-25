# Simultaneous short pairs in disjoint physical regions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Continue [distance (2)–(6)](overlap_charged_distance_dec25.md)
at **9765faafa70ad6e4544e733a2421d659623755d2**.
Use [the original positive measures](overlap_charged_measures_dec25.md),
blob **c95dc4d0c3ae2887d4650edd39ced0b3a5014bcc**.
Fix the period $d$ and a finite list of closed regions
$S_1,\ldots,S_k$ at positive mutual distance in the
physical torus. In each region place two complete
pairs of signs $\sigma_j,\sigma'_j$. Denote the resulting
$2k$-argument measure by $\mu_N$ in this proof.
For any $p>2$,
$$
 \boxed{\displaystyle
      \int_{\prod_{j=1}^k(S_j\times S_j)}
         \prod_{j=1}^k r(x_j,y_j)^p\,d\mu_N
                                      \le C_{d,k,S,p}.}            \tag{1}
$$
There is just one gauge integral and one vacuum
division. A product of estimates of the separate
means would not prove (1).

## 1. Which factors require a small-scale estimate

Take real smooth cutoffs $\zeta_j$ between zero
and one, equal to one on $S_j$ with supports
separated by $\Delta>0$. For $m_j\ge1$ integral
and an independent axis in each region use the
joint test
$$
                 \prod_{j=1}^k
              \zeta_j(x_j)\zeta_j(y_j) f_{m_j}(x_j,y_j)
$$
of distance §2. It kills all partial diagonal
jets through total order three, by the fourth
difference within each region and the separation
between regions. Therefore the renormalized
integral of [scalar (6)](overlap_division_scalar_dec24.md)
is exactly this reading by measures §2. Use
the finite terminal expression there before
the absolute bound (7). Each of the five product
terms for region $j$ supplies two smooth profiles
with individual supremum plus Lipschitz norm at
most $C m_j$. The number of labels is fixed.
We give the bounds for a coefficient before
recombining the five terms except where the
recombination is needed.

1. A terminal nonscalar product costs at most
   $C_{k,d}\prod_i m_{j(i)}$ over its actual labels
   $i$ belonging to regions $j(i)$. Indeed
   [collision (9)–(11)](overlap_division_collision_dec24.md),
   blob **ac6ed47efd644e24705294419e44df5f2dff848e**,
   at level zero uses the sup plus Lipschitz
   costs of tests §1 on each argument. Only a fixed
   number of terms of the labeled expansion of the
   terminal exponential and packing contribute.
   The unmarked absolute bound and the vacuum lower
   bound are the ones in scalar §4.
2. A scalar with labels from different regions
   has zero local subtraction. Before subtraction
   its contribution at a root of level $s$ obeys
   scalar (2) in the scale test norm. If it is
   nonzero, its support with all descendants
   meets two of these regions, by
   [connected §1](overlap_division_connected_dec24.md)
   and [tests §1](overlap_division_tests_dec24.md).
   The diagonal lift in collision (6)–(7) evaluates
   the original arguments at **one** microscopic
   site and has the same support property.
   Thus at cover size $n$,
   $C(1+n)L^{-9s/10}\ge\Delta$. The absolute bound
   summed over steps and roots, after factoring
   out $\prod_i m_{j(i)}$, is at most
$$
       C_{k,d}
          \sum_{\substack{s\ge0\\\mathrm{levels}}} L^{4s}
          \sum_{\substack{n\ge1,\ C(1+n)L^{-9s/10}\ge\Delta\\
                           \mathrm{cover\ sizes}}} e^{-2n}<\infty .
$$
   Here we dropped the additional gains from the
   radii and scalar (2). We used the Lipschitz
   bound of a full profile to bound all its
   restrictions at levels $s\ge0$.
3. There are no linear scalars. A scalar confined
   to one region therefore uses **both** its
   labels. It leaves neither label in any other
   factor. Sum the five products on those two
   arguments first. The local Taylor subtraction
   is zero in this sum. The change due to the
   prescribed bare preimage is also zero: at
   degree two the change is a linear propagation
   of an operator reading the two profiles at one
   microscopic site. This holds separately for
   the extracted scalar at each step by linearity
   with the auxiliary assignments fixed. Thus
   [distance (3)–(5)](overlap_charged_distance_dec25.md)
   give a cost $C_{d,\eta}m_j^{2+4\eta}$ for the
   sum of those scalar contributions. Multiplying
   each argument by $\zeta_j$ preserves (4)
   there: the two fixed multipliers have bounded
   scale test norms, and divide out of the
   cancellation of Taylor terms of the exponentials.

The label sets of the factors are disjoint.
For each region without a two-label scalar of
its own there are at most two profile factors
of cost $C m_j$ in items 1–2. Sum the at most
$5^k$ choices left after item 3, and the finite
partitions of the labels. For $0<\eta<1/10$
this proves
$$
       0\le \int \prod_{j=1}^k
              \zeta_j(x_j)\zeta_j(y_j)f_{m_j}(x_j,y_j)\,d\mu_N
                \le C_{d,k,S,\eta}\prod_{j=1}^k m_j^{2+4\eta}.       \tag{2}
$$

## 2. Independent shell sizes

Choose $4\eta<p-2$. On a product of shells
$d\,2^{-l_j-2}\le r(x_j,y_j)\le d\,2^{-l_j-1}$
set $m_j=2^{l_j}$ in (2). Sum the $4^k$ axis
choices to get a lower bound $4^k$ on the joint
multiplier on this product in the stated regions.
Positivity of the full measure, including every
singular term, now proves (1) by summing
$$
                C_{d,k,S,\eta,p}
                      \prod_{j=1}^k 2^{-(p-2-4\eta)l_j}
$$
over all nonnegative shell labels. The estimate
also proves uniform decay at any one of the pair
diagonals after multiplication by the weights in
(1). No independence of the separated regions
or factorization of connected coefficients was
used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
