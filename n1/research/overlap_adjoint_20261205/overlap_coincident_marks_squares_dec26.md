# Subtracting two overlapping current rows in the positive paired calculation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the occupied pair convention of §116.5, (116.10)–(116.11),
and the shared substitutions of Proposition 118.6 and Lemma 118.7,
pp. 954–955. The following is the finite adjoint algebra on each
original draw. It uses neither an inverse of the massless overlap
nor a restriction on its index.

* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Square (1)–(3)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Variation (1)–(3)](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Retained (1)–(2)](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Insertions (1)–(2)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Exterior §1](overlap_spectrum_exterior_dec25.md)
  **fb94676393851a3b4e089dc5dd2e883c0c5c85b0**.
* [Paired §§1–4](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Graph (4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Block (2)](overlap_microscopic_marks_block_dec26.md)
  **c59bd402aae03b0d063e9504350be1bb5e587fdd**.
* [Exchange (4)–(8)](overlap_microscopic_marks_exchange_dec26.md)
  **99fcd470bc5b7c7757f1745d07e88af527def71b**.

## 1. Complete pairs on the output

Use the massless adjoint Majorana overlap trajectory of Block
with periodic SU(2) links, antiperiodic spin in all four axes
and zero center background. Work at fixed links and auxiliary
choices. In the **source** convention of Words use the ordered
centered letters $fX$ for chiral rows $f$ and write
$f'=\bar f J_{\rm spin}$ for the partner, so $f''=-f$.
Let $\sigma_f$ be the chirality, $1$ or $-1$.
The positive pair is $\sigma_f(fX)(f'X)$.

Use a finite list of complete output lines, each with both
rows in that order. These can be all the lines of the auxiliary
column $B_s$ at observing level $s$, enlarged by any further
complete lines. No orthogonality or independence is required.
Write $T_I$ for the vector on **all subsets of individual
output slots**, with the ordered list $I$ ahead of that subset
as in Retained. Put $T=T_\varnothing$. For the complete-line
reading $\xi$ of Variation (2) write
$$
        p_I=\langle\xi,T_I\rangle,\qquad
        p=\langle\xi,T\rangle=\|T\|,\qquad
        P(f)=\sigma_f p_{ff'},\qquad
        P(f,g)=\sigma_f\sigma_g p_{ff'gg'} .                       \tag{1}
$$
These $P$ are the $P_s$ of Retained, with the indicated output
list. They are nonnegative, including at a repeated line. Retained
(1) implies
$$
 \begin{aligned}
    \|T_f\|^2+\|T_{f'}\|^2&=2pP(f),\\
    \sum_{\substack{u=f,f'\\v=g,g'\\\mathrm{row\ choices}}}
             \|T_{uv}\|^2&=2pP(f,g)+2P(f)P(g).
 \end{aligned}                                                     \tag{2}
$$
All vector norms are coefficient Hilbert norms. We will use one
constant depending only on the number of output slots. This number
is fixed at fixed $s$ and period with a fixed number of additional
probes. The unscaled currents themselves may involve the whole
microscopic lattice.

## 2. The contracted quadratic identity

For an output coefficient array $v$ let $Rv$ have entry at the
ordered slots $E$ equal to the sum of $v(E,D)$ over all subsets
$D$ of complete lines, weighted by the product of their chiralities.
Interpret $D$ as its list of paired slots in order, use the
alternating extension of $v$ and put a repeat equal to zero.
Thus $(Rv)(\varnothing)=\langle\xi,v\rangle$. This is the product
over the lines of $1+\sigma\partial_2^L\partial_1^L$ on their
two exterior variables, with $\sigma$ their chirality. Moving a
pair past $E$ is even. The inverse uses the minus signs in place
of the plus signs. Both maps are bounded at the stated fixed
dimension. We have for arbitrary additional rows
$$
 \boxed{\begin{aligned}
   p\, R T_{fg}
       &=p_{fg} R T-[R T_f]_1\wedge(R T_g),\\
   p\,p_{fgkl}&=p_{fg}p_{kl}-p_{fk}p_{gl}+p_{fl}p_{gk}.
 \end{aligned}}                                                   \tag{3}
$$
Here $[\,\cdot\,]_1$ takes just the part of exterior degree one
in the output and $k,l$ in a word are also rows. We give the verification since
the linear reading $\xi$ must act on the same gauge field.

First take any exterior Gaussian with nonzero scalar, that is, a
scalar times the exponential of a quadratic form in the ordered
variables of the extra rows and the output. Contraction by one
factor $1+t\partial_2^L\partial_1^L$ preserves this form if the
new scalar is nonzero. In fact write its exponent as
$x_1 x_2 A+x_1 u+x_2 v+Q$, using the two contracted variables
$x_1,x_2$ first, linear forms $u,v$ on the others and a quadratic
$Q$. Apart from the scalar the new polynomial equals
$$
 \begin{aligned}
 e^Q\{1+tA-tuv+x_1u+x_2v+x_1x_2(A-uv)\}
  &=(1+tA)e^Q
       \exp\!\left(\frac{-tuv+x_1u+x_2v+x_1x_2 A}{1+tA}\right).
 \end{aligned}
$$
To check the last term multiply the two exponentials on $uv$
and on the terms involving $x_1,x_2$. The coefficient of
$x_1x_2uv$ is $-(1+tA)/(1+tA)=-1$ after multiplying by the
scalar. For the contracted Gaussian expand first on the variables
of $f,g$ as in this calculation, then on the ones of $k,l$.
The coefficient of the first two variables is the internal
pair minus the product of the two linear forms, times the
remaining Gaussian. With scalar $p$ and remaining exponent
$Q$, the single rows give $p u e^Q$ and $p v e^Q$.
We need $p^2 u v e^Q$ in (3), so take just $p u$
from the first of them and leave the second intact.
Taking both complete polynomials would give the incorrect
factor $e^{2Q}$. This proves (3) after multiplication by
the scalar of that Gaussian. Both equations are polynomial
in all contraction parameters, so they hold even at a zero
intermediate or final scalar.

By Words §2 and Exterior §1 the actual initial polynomial is
a product of such an exponential and compulsory two-slot top
forms with their signs. Replace each compulsory form by that
form plus a common nonzero scalar $z$. Each factor then equals
$z$ times the exponential of the form divided by $z$. Substitution
of any rows remains linear in the underlying variables. Apply
the established polynomial equations and take $z=0$. This proves
(3) also on each saturated component. The deformation is only
a polynomial argument inside the finite calculation.

Consequently, for a number $c$ and $p>0$,
$$
 \left\|T_{fg}-cT-\frac{p_{fg}-c p}{p}\,T\right\|
                  \le C\sqrt{P(f)P(g)} .                            \tag{4}
$$
Indeed divide the first line of (3) by $p$, use (2) once on
each of the two factors and undo $R$. The exterior multiplication
norm can be bounded by the product of the absolute coefficient
sums. When $p=0$ omit the multiple of $T$ containing $1/p$ in
(4). The same upper bound follows directly from the second line
of (2). In particular
$$
          \|T_{fg}-c T\|\le |p_{fg}-c p|+C\sqrt{P(f)P(g)}
$$
on every rank. The estimate (4) also allows one to **sum first**
in $p_{fg}$ for a sum of bilinears.

## 3. Centering the two complex readings

All centered coefficients obey conjugation by taking the
partner of every row in order. Indeed the paired blocks of
Words §2 have skew coefficient matrices real on the displayed
two-spin frames, with each block a multiple of $J$ and
$J J J^T=J$. The same statement holds on the compulsory
forms. Paired changes of basis commute with taking the partner.
On a complete line the change from $(u,u')$ to $(u',-u)$
preserves the wedge. Hence
$$
             p_{f'g'}=\overline{p_{fg}},\qquad
             p_{f'g}=-\overline{p_{fg'}} .
$$
Substituting into the second line of (3) gives
$$
     pP(f,g)=P(f)P(g)
              -\sigma_f\sigma_g\big(|p_{fg}|^2+|p_{fg'}|^2\big).
                                                                    \tag{5}
$$
If the chiralities agree, $\|T_{fg}\|\le C\sqrt{P(f)P(g)}$
by (2) and (5), including at $p=0$.
If they differ, put for any two numbers $c,d$
$$
 \begin{aligned}
   A&=P(f,g)-2\operatorname{Re}(\bar c\,p_{fg}+\bar d\,p_{fg'})
                      +(|c|^2+|d|^2)p,\\
   p A&=P(f)P(g)+|p_{fg}-c p|^2+|p_{fg'}-d p|^2 .
 \end{aligned}                                                     \tag{6}
$$
Here $A\ge0$ also at $p=0$: (2) implies $T=0$ and (5)
implies $P(f)P(g)=0$, so $T_{fg}=T_{fg'}=0$ by (2).
In that case $A=P(f,g)$. Thus
$$
 \boxed{\displaystyle
     \|T_{fg}-cT\|+\|T_{fg'}-dT\|\le C\sqrt{p A}.}                   \tag{7}
$$
The analogous assertions for partners follow by the same
calculation or conjugation on the complete output.

For the application it matters that $A$ is a **linear** reading
of a four-letter subtraction. In the exponent of the extra
sources subtract the numbers $c,d$ on $(f,g),(f,g')$ and
their partner values $\bar c,-\bar d$ on $(f',g'),(f',g)$,
with skew extension and zero on $(f,f'),(g,g')$. Take the
coefficient in order $f,f',g,g'$ and apply $\xi$. Its negative
is exactly $A$. Indeed the sign on the two complete lines
is $-1$, and the cross-pair signs in the four-slot coefficient
are minus, plus. The terms linear in $c,d$ after negation are
$-2\operatorname{Re}(\bar c\,p_{fg}+\bar d\,p_{fg'})$ and the
double subtraction gives the last term in (6). Centering only
one complex reading leaves the square of the other in that
formula. For two overlapping physical rows we will take both
numbers from the **unconditional** single pair with its original
vacuum denominator. No change in the measured prescription
has been made by using this auxiliary bound.

## 4. Neutral bilinears with many summands

Consider any finite family of rows $f_i$ of chirality $+1$
and $g_i$ of chirality $-1$, and a number $c$. Take
$$
      B=\sum_{\substack{i\\\mathrm{summands}}}
                    b_i (f_iX)(g_iX).
$$
For this paragraph use $\bar B$ for the sum with coefficients
$\bar b_i$ and both rows replaced in order by their partners.
Write $T_B$ and $p_B$ by linearity on the ordered words, with
$1$ giving $T,p$. Define the real number
$$
 \begin{split}
    A_B={}&\operatorname{Re}p_{(B-c)(\bar B-\bar c)}
            +2\sum_{\substack{i,j\\\mathrm{summands}}}
                       |b_i b_j|\,P(f_i,g_j).
 \end{split}                                                       \tag{8}
$$
Then $A_B\ge0$ and
$$
 \boxed{\displaystyle
       \|T_B-cT\|
             \le\sqrt{p A_B}
                 +C\sum_{\substack{i\\\mathrm{summands}}}
                            |b_i|\sqrt{P(f_i)P(g_i)} .}             \tag{9}
$$
The constant is independent of the number of summands.
It is essential here to keep the first term in (8) signed.

To prove this, (3) gives
$$
 \begin{aligned}
 |p_B-cp|^2-p\,p_{(B-c)(\bar B-\bar c)}
   &=\sum_{\substack{i,j\\\mathrm{summands}}} b_i\bar b_j
       \left(p_{f_i f_j'}p_{g_i g_j'}-p_{f_i g_j'}p_{g_i f_j'}\right).
 \end{aligned}                                                     \tag{10}
$$
By (5) the absolute value of the first product is at most
$$
   \sqrt{P(f_i)P(g_j)P(f_j)P(g_i)}
                   \le p\sqrt{P(f_i,g_j)P(f_j,g_i)} .
$$
The second product has the same last bound by (5) directly.
Use the arithmetic mean of the two paired readings and
interchange $i,j$ in one half of the sum. This proves
$|p_B-cp|^2\le p A_B$. For $p>0$, sum the vector identity
estimated in (4), before taking its norm on the component
parallel to $T$. This proves (9). For $p=0$, (2) and (5)
give $T_{f_i g_i}=0$ for each summand. To see nonnegativity
of $A_B$ here as well, append every microscopic line to
the output with both rows multiplied by $\sqrt t$, $t>0$.
The new complete-line reading on the empty list is positive
since the full microscopic coefficient vector has a nonzero
entry by Words §1 and Variation (1). At $t=0$ the readings
in (8) are the previous ones by polynomial continuity.
This auxiliary extension is used solely for that sign,
so its output dimension never enters the estimate.

For example take the same-row pair $f_i,g_i$ at each original
site and color, with fixed spin components. At this stage
(9) holds for the sum of all these local bilinears. A
same-chirality sum already has the bound by the last term
in (9) using (5), without the first term or a scalar. The
identities do not estimate the integrated signed term in
(8). Its cancellation is a question for the integrated
connected arrays. Nor do they bound arbitrary elementary
path sums after these rows are inserted.

For all these identities the source-to-field conversion
on an even list of $k$ odd letters is $(-1)^{k(k-1)/2}$
on the **whole** coefficient. The pair subtraction used in
(6) is on the centered source coefficient. In field order
the known clover correction of Graph (4) still has the
positive sign there. No new scalar subtraction of the
physical product is prescribed here.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
