# Quadratic and higher responses at fixed classical gluino field

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955 as in
Source. We take the real massless adjoint fit and all the
hypotheses of Source and Exchange.

* [Source (1)–(6)](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Exchange (1)–(8)](overlap_microscopic_marks_exchange_dec26.md)
  **99fcd470bc5b7c7757f1745d07e88af527def71b**.
* [Graph (1)–(4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Marked (1)–(10)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.
* [Two-current (12)–(19)](double_current_legendre_contacts_dec08.md)
  **b7e0a3ef6ad909ba5007fa9b676501a9a087f98a**.
* [Amputation (7)–(9)](full_source_legendre_axial_dec07.md)
  **6bf054b919411cb4bde43e428df8ca2a752c26c7**.
* [Words (2)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Insertions §2](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Line §§3–4](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.

## 1. The coefficient being compared

Use the fixed period $d$, observing level $s$, one fixed
positive physical width $u=ab$ with the original block
noise and all its odd coordinates, and the gauge tilts of
Source §1. Keep both normalized microscopic current marks
including their full terms of Graph (4), with arbitrary
overlap of the supports. Include all saturated sectors,
antiperiodic spin on all axes, periodic SU(2) links and
the trivial center background. Work in the source order
of Marked (1)–(4), with ordinary source $\eta$, classical
field $\varphi$ and two odd marks $\tau_1,\tau_2$. Put
$$
   F(g,\varphi)=
      \left.\partial_{\tau_2}^L\partial_{\tau_1}^L
                   \mathcal K(g,\varphi;\tau)\right|_{\tau=0},
   \qquad z(g)=Z(g,0;0)/\mathcal Z ,
$$
where $g$ denotes the real gauge parameters and $\mathcal Z$
is the original untilted vacuum. Brackets with a subscript
$k$ select homogeneous degree $k$ in the displayed odd
variables. Norms are coefficient Hilbert norms. All estimates
include every fixed number of gauge derivatives on the box
of Exchange, including noninvariant tests. The coefficients
of $\Gamma$ of positive classical degree have the same
two-mark derivative as those of $\mathcal K$.

Use the degree two polynomial in $\eta$ denoted below by
$D(g;\eta)$ whose alternating entries are as follows. Entries
between different cells vanish. In a common cell with root
colors $i_0,j_0$ and spins $\alpha,\beta$ they are
$$
 \delta_{i_0j_0}
      \int e^{g\cdot h(W,A)}\,
          d(W_*H_{\rm Haar})(W)\,dD_{\alpha\beta}(A) .             \tag{1}
$$
Here $D_{\alpha\beta}$ is exactly Source (4) for this cell,
$h$ is the specified list of gauge tests and the color
metric is the one in Source (5). Entries mean two ordered
left derivatives, so the polynomial sums each pair once
in increasing order. No tilt normalization is included
in (1).

For every $\epsilon>0$,
$$
\boxed{\begin{aligned}
 [F]_0
    &=-\langle\mathsf T_N(12)\rangle_{g,0}
                              +O_\epsilon(a^{3-\epsilon}),\\
 [F]_2
    &=z(g)^{-1} D(g;2C\varphi)
                              +O_\epsilon(a^{1-\epsilon}),\\
 \|[F]_k\|&\le C_{\epsilon,k}a^{k/2-1-\epsilon}
                                      &&(k\ge4\text{ even}).
\end{aligned}}                                                     \tag{2}
$$
The matrix $C$ is the original charge matrix. Odd degrees
vanish. The first error is exactly zero for invariant tests.
With the **same** chiralities on the two centered current
letters, one has
$$
           \|[F]_k\|\le C_{\epsilon,k}a^{k/2-\epsilon}
                               \qquad(k\ge2\text{ even}).           \tag{3}
$$
In (2) the zero-degree ratio has the limit of Graph §4
on the common fixed graph and chosen subsequence. The
estimates themselves compare at the same cutoff.

## 2. The sign and the scalar division

Write $U_0$ for the zero-mark coefficient of Source (1),
$U_i$ for the corresponding singleton coefficients and
$U_{12}$ for the two-mark coefficient there. These
polynomials depend on $(g,\eta)$. In the exponential of
the marks, moving $\tau_2$ to the left of the first odd
field gives the term $-O_1O_2$ in the two-mark coefficient.
The term already carrying the two marks contributes with
its given sign. This includes the negative of the fine
clover pairing in field formula Graph (4). Hence
$$
 \begin{aligned}
 F(g,\varphi)&=\left[
       U_{12}/U_0+(U_1/U_0)(U_2/U_0)
                         \right]_{\eta=\eta(g,\varphi)}
                               +\mathcal X(g,\varphi),\\
 \eta(g,\varphi)&=\text{inverse source at zero marks}.
 \end{aligned}                                                      \tag{4}
$$
In fact the common noise cancels in each ratio before
source substitution. The product has the plus sign since
$(\tau_1 U_1)(\tau_2 U_2)=-\tau_1\tau_2 U_1 U_2$
in the logarithm. The last term is the positive exchange
of Exchange (1), by Marked (4). In particular it would
be incorrect to put another minus sign on $U_{12}$.

At degree zero $[U_0]_0=z(g)$ has the strictly positive
lower bound of Exchange §3. Every positive even degree
$j$ of $U_0$ costs $C_{\epsilon,j}a^{j/2-\epsilon}$
by Exchange (4). The same holds for $1/U_0$ by the
finite expansion around $z(g)$ since the degrees add.
The odd degrees of $U_i/U_0$ cost
$C_{\epsilon,j}a^{j/2+1-\epsilon}$, so the product of
the two singletons starts in degree two with exponent
$j/2+2$ at degree $j$ before the loss. Parity gives
the other zeros. Here and throughout we divide the
allowed loss among the bounded number of factors in
each term, using the fixed exterior dimension.

By Source (2) the zero-degree part of $U_{12}$ is
bounded. Its positive even degrees $l$ have exponent
$l/2-1$ before the loss. Multiplying by $1/U_0$ gives
the exponent $j/2-1$ at positive even degree $j$,
including terms with $l=0$ which actually have exponent
$j/2$. This increases to $j/2$ throughout in the case
of (3). At degree two one has more precisely
$$
     [U_{12}/U_0]_2
       =z(g)^{-1}[U_{12}]_2
                -z(g)^{-2}[U_{12}]_0[U_0]_2
       =z(g)^{-1}D(g;\eta)+O_\epsilon(a^{1-\epsilon}) .             \tag{5}
$$
Here the diagonal term is Source (5) integrated against
the tilt and the other cells obey Source §1. Thus
$\|D(g;\eta)\|\le C_\epsilon a^{-\epsilon}$ in source
coefficients. This last estimate alone allows a
nonvanishing quadratic term.

## 3. Pullback to the classical variable

The zero-mark source inverse has no constant term.
The linear part is $2C\varphi+O_\epsilon(a^{1-\epsilon})$
by Exchange (5), including the noise change, since the
body of the direct map is $C^{-1}/2+O_\epsilon(a^{1-\epsilon})$
with inverse bounded by $2b/(b+1)$. Each term of odd
degree $l\ge3$ in the inverse costs
$C_{\epsilon,l} a^{(l+1)/2-\epsilon}$ by Exchange §3.
Thus a source term of positive degree $j$ contributing
to degree $k$ in the classical field gains at least
$$
      \sum_{\substack{1\le i\le j\\\mathrm{substituted\ slots}}}
                     (l_i-1)/2=(k-j)/2
$$
in exponent, using the linear terms at cost zero in this
count. The constant contributes only to degree zero.
The exchange costs $C_{\epsilon,k}a^{3+k/2-\epsilon}$
by Exchange (2). This proves the higher-degree bounds
in (2) and (3). At degree zero use Exchange (8) with
the sign just derived. At degree two only the linear
inverse can enter (5). Replacing it by $2C$ on both
slots costs at most $C_\epsilon a^{1-\epsilon}$
by the bound after (5), taking half the loss on each
factor. This proves the middle line of (2), also with
any fixed number of gauge derivatives by the product
rule and the differentiated estimates of Exchange.

For two opposite current chiralities the only entries
of (1) that can survive are the **four mixed-spin
entries in a cell**. Indeed the centered physical
two-label coefficient has charge zero modulo four
by Insertions §2, including a neutral bilinear and
the scalar. A pair of equal spin chiralities in
Source (4) has charge two modulo four, and the
transport is spin independent. At empty auxiliary
output Words (5) makes every such term zero pointwise.
For a mixed pair the total number of plus letters
equals that of minus letters in each term, so the
only contributing index in (1) is exactly zero.
This statement does not require invertibility at
index zero. It does not discard any sector from the
original source integral. The charge matrix preserves
the spin splitting in the paired frame of Words.
Thus the leading pullback in (2) has the same
restriction.

In particular for the fixed gauge tests, vanishing of
the entire positive-degree two-mark response in the
cutoff limit is equivalent to vanishing of (1) entry
by entry. One implication follows from (2). In the
other direction the scalar $z(g)$ is uniformly
bounded above and $(2C)^{-1}$ is fixed, so undo
the pullback in the second line. With derivatives
use the same implication through all orders up
to the requested one. This equivalence does not
extend the estimate to several noise widths,
unmodified bare vectors that grow with the cutoff,
or the local Ward variation of Two-current.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
