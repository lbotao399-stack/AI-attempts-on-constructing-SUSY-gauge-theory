# Scientific review of the complete-line calculation for coincident rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2 and
E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote the
proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct same-family
internal AI reviewer. I also reviewed Graph, Paths and Exchange.
The estimate in §4 below is my additional observation.

**ACCEPT [Squares §§1–4](overlap_coincident_marks_squares_dec26.md)**
at revised blob **31f226116b807d4c9c47e16294f860d50a0b0911**.
All ten local inputs agree with
**3cd1e70857059c08f0d5b1acd38c6cfa0446986a**, in particular
[Words §§1–2](overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1**,
[Square (1)](overlap_division_square_dec24.md)
**d9abbdc1ba3f43b8fa719d4d302433128f12b480**,
[Variation (1)–(2)](overlap_division_variation_dec24.md)
**f6e9d24b8419e44b639dad8bb11cff2326f6cebb** and
[Retained (1)](overlap_division_retained_dec24.md)
**59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**, gives the occupied
ordering in (116.10)–(116.11) and the shared substitutions on
pp. 954–955. Every identity below is on one draw.

## 1. Negative control and correction

I rejected the first equality of (3) in
**f63bde059225bf8df083ca47151ae3e9ba8b994f**.
Take one mixed block of Words §2 with both rotation coefficients
$1/\sqrt2$. Keep all four coordinate slots, the first pair
positive and the second negative. In their exterior variables
$x_1,\ldots,x_4$ the output polynomial is
$$
 T=\tfrac12(1+x_1x_4-x_2x_3-x_1x_2x_3x_4).
$$
For the first and second coordinate rows $f,g$ one has $p=1$
and $p_{fg}=1/2$. In the coefficient of $x_1x_2x_3x_4$ the three
expressions give
$$
 \begin{aligned}
  p_{fg}RT-pRT_{fg} &\longmapsto -1/4,\\
  (RT_f)\wedge(RT_g)&\longmapsto -1/2,\\
  [RT_f]_1\wedge(RT_g)&\longmapsto -1/4 .
 \end{aligned}
$$
The two full single-row polynomials give two copies of the residual
Gaussian. The revised projection leaves exactly one.

In the general calculation the single-line contraction on the
Gaussian changes its scalar by the factor $1+tA$. Its mixed
quartic numerator after extracting this scalar is
$-uv/(1+tA)^2-tAuv/(1+tA)^2=-uv/(1+tA)$.
The two-line and four-letter identities in revised (3) follow
by coefficient extraction. The identities are polynomial after
multiplication by $p$ as displayed there. The nonzero-scalar
calculation holds on a neighborhood of zero contraction parameters
when the initial scalar is nonzero. The extension through arbitrary
intermediate zeros follows by polynomial identity. For every
compulsory two-form its square vanishes after any linear substitution.
Replacing it by itself plus $z$ gives the nonzero initial scalar
calculation for $z\ne0$, and setting $z=0$ retains all saturation
sectors. There is no division by the original vacuum coefficient.

## 2. Conjugation and subtraction

The ordered partner of a partner is the negative of the original
row. The replacement of each complete output pair by its two
partners preserves its wedge. Applying the second equality of (3)
to $f,f',g,g'$ therefore gives
$$
  p\,p_{ff'gg'}=p_{ff'}p_{gg'}-|p_{fg}|^2-|p_{fg'}|^2 .
$$
For opposite chiralities the sign on the complete pair product is
negative. In the four-letter order, multiplication by the subtraction
exponential contributes
$$
   2\operatorname{Re}(\bar c\,p_{fg}+\bar d\,p_{fg'})
       -(|c|^2+|d|^2)p .
$$
Negating the resulting coefficient gives $A$ in (6). The mixed
term involving $p_{f'g}$ uses $p_{f'g}=-\overline{p_{fg'}}$.
Both complex readings are needed. At $p=0$, (1) forces $T=0$.
In opposite chirality (5) then forces both pair readings and
$P(f)P(g)$ to vanish, and (2) kills the corresponding two-row
vectors. Thus $A=P(f,g)\ge0$. For equal chiralities (2) and (5)
instead give $\|T_{fg}\|^2\le4P(f)P(g)$, also at $p=0$.

## 3. Sums of neutral bilinears

For the order $f_i,g_i,f_j',g_j'$ the two cross products in the
second identity of (3) have signs minus and plus. Moving them
to the other side gives exactly (10). The scalar terms cancel
since $p_{\bar B}=\overline{p_B}$. For each product the bound
from (5) is $p\sqrt{P(f_i,g_j)P(f_j,g_i)}$. The sum of the two
bounds costs at most $p(P(f_i,g_j)+P(f_j,g_i))$.
The symmetry of $|b_i b_j|$ yields the coefficient two in (8).
No estimate by the number of summands has entered. Summing (4)
on the component parallel to $T$ before taking its norm retains
$|p_B-cp|$ there and proves (9). Positivity of $A_B$ at $p=0$
uses the appended microscopic pairs only to pass a polynomial
inequality to $t=0$. For $t>0$ the component with no old output
slots contains a nonzero microscopic coefficient at some degree
since the original coefficient map is unitary. Thus this argument
uses no dimension-dependent constant in the limit.

## 4. Additional bound by the reviewer

In fact (4) permits $C=2\sqrt6$ independently of the number of
output slots. Consider $p>0$. Let $h$ be a combination of the
output rows of one chirality, with coefficient vector of Euclidean
norm one in the **output coordinates**. Its partner also has
unit coefficient norm. Inserting either row just before the free
output slots acts by left exterior differentiation of norm at
most one, by the canonical anticommutation relations. For example
$T_{fh}$ is that derivative of $T_f$. Hence (2) gives
$$
 \begin{aligned}
  2pP(h)&\le2p^2,\\
  2pP(f,h)+2P(f)P(h)
      &\le 2(\|T_f\|^2+\|T_{f'}\|^2)=4pP(f).
 \end{aligned}
$$
Let $w=[RT_f]_1$ be the output linear form. Its evaluation on the
coefficient vector of $h$ is $p_{fh}$. By (5) its squared modulus
is at most $P(f)P(h)\le pP(f)$ in the chirality of $f$, and at
most $pP(f,h)\le2pP(f)$ in the opposite chirality. On the
orthogonal direct sum in the output this gives
$\|w\|^2\le3pP(f)$.

On each output line $l$ let $w_{l,1},w_{l,2}$ be the two
coefficients in its prescribed order, $\sigma_l$ its chirality,
and $\partial^L_{l,1},\partial^L_{l,2}$ the corresponding
left derivatives. Direct anticommutation gives the operator identity
$$
 R^{-1}(w\wedge)R
    =w\wedge-
        \sum_{\substack{l\\\mathrm{output\ lines}}}
             \sigma_l(w_{l,1}\partial^L_{l,2}
                       -w_{l,2}\partial^L_{l,1}).
$$
The second term is one exterior derivative in a vector of norm
$\|w\|$, since each pair of coefficients was rotated isometrically.
The two terms together cost at most $2\|w\|$. Applying this to
$T_g$ in (3) and dividing by $p$ bounds the residual by
$$
   \frac{2}{p}\sqrt{3pP(f)}\sqrt{2pP(g)}
            =2\sqrt6\sqrt{P(f)P(g)}.
$$
The $p=0$ bound in (2) is already sufficient. This observation
strengthens only the finite algebra constant.

I ran **git hash-object**, **git rev-parse**, **sed**, **rg**
and **python3 -I -B -W error** on the
[square](check_overlap_division_square_dec24.py),
[retained](check_overlap_division_retained_dec25.py) and
[exterior](check_overlap_spectrum_exterior_dec25.py) checks.
All passed. Independent Gaussian integer calculations used
180 configurations, including 135 with zero microscopic vacuum
coefficient and 85 with $p=0$. The corrected vector, partner
and conjugated operator identities passed on 540 row pairs.
The old vector identity failed on 62. I checked both complex
subtractions on 180 pairs and (8)–(10) with 840 ordered summand
pairs, including 39 configurations with $p=0$ and $A_B>0$.
These tests and this acceptance supply no bound on the integrated
signed term in (8), general path sum, grade or spectral gap.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
