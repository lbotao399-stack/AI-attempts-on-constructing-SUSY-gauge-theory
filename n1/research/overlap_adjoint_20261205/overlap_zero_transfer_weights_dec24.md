# A single scalar for all choices of low insertions at a fixed rank

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C18 and D02.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [laws (1)–(4)](overlap_zero_transfer_laws_dec24.md)
and [descent (1)](overlap_zero_transfer_cells_dec24.md)
through **525f4806da5ea841cadee5e84e1a96b2a4a8e75b**.
Choose $0<b_0<\pi^2/3<B$ and the same $a,N,\beta,\ell$.
All probabilities below use the original gauge factor and
one Majorana power.

## 1. Sorted products without a cost per possible mark

Take $a/\sqrt\ell\le w\le a$ and sort the quartets of
[the original polynomial](overlap_exterior_marks_dec13.md)
so $v_1\le\cdots\le v_{3V}$ in squared singular value.
Set $n_w=\#\{l:v_l\le w^2\}$. For $0\le k\le3V$ define
$$
 \begin{aligned}
 d_k(w)&=(a^2)^{\min(k,n_w)}
   \prod_{\substack{\min(k,n_w)<l\le3V\\\mathrm{quartets}}}v_l,
 &D_k(w)&=\int d_k(w)\,d\mu_\beta .
 \end{aligned}                                                       \tag{1}
$$
In particular $d_0=p_0$ and $D_0=Z_0$. These products
require no selection of vectors in a degenerate eigenspace.
They are nondecreasing in $k$. They include charge on
$p_0=0$ as soon as all zero quartets can be taken.
At $w=a$ this is the maximum over choices of at most $k$
quartets of the product replacing each chosen $v_l$ by
$a^2$. At $w<a$ restrict the choices to $v_l\le w^2$.

Write $W_k$ for the probability with density $d_k(w)/D_k(w)$
against $d\mu_\beta$. For a column $v$ of descent (1),
for all $0\le k\le N^2$ and every allowed spectral height $t$,
$$
 \boxed{\displaystyle
     \mathbb E_{W_k}\langle v,B_t v\rangle
                     \le C\ell^2\beta^{-\epsilon/8}.}              \tag{2}
$$
The bound on counting moments in descent (1) holds even
through $k=3V$ since it uses only gauge invariance.

To prove (2), use the nonnegative weights
$p_{2l}$ of laws (1) and put
$g_k=\sum_{\substack{0\le l\le k\\\mathrm{counts}}}p_{2l}$.
Pointwise
$$
             d_k(w)\le g_k\le (1+3V/w^2)^k d_k(w).                \tag{3}
$$
For the lower bound expand one as $v_l+(1-v_l)$
on the first $\min(k,n_w)$ places in the complementary
product in (1). Each resulting monomial occurs in $g_k$.
For the upper bound a choice of $l$ marks costs at most
the product after deleting the first $l$ singular quartets.
Through $l\le\min(k,n_w)$ multiplying this product by
$a^{2l}$ gives $d_l(w)\le d_k(w)$. Further deletions
cost at most $w^{-2}$ each. Thus each term costs at most
$w^{-2l}d_k(w)$. Use $\binom{3V}l\le(3V)^l$ and the
binomial formula. This proves (3) also at exact zeros.

Where $g_k>0$ distribute $d_k(w)$ among the laws by
the factors $p_{2l}/g_k$ for $0\le l\le k$. Take zero
otherwise. For each $l$ denote the fraction of $P_{2l}$
retained by $\alpha_l$. For $\alpha_l\ge e^{-N^3/\beta^2}$
the normalized piece is gauge and translation invariant
and satisfies laws (2) at count $l$. Apply descent (1).
All smaller pieces together have $W_k$ mass at most
$$
   e^{-N^3/\beta^2}(1+3V/w^2)^k\le e^{-N^3/(2\beta^2)}
$$
since $\log(1+3V/w^2)\le C\log N$ and $k\le N^2$.
Their conditional squared counting norm averaged over
site rotations is at most $5/4$ by descent §3.
Thus (2) has no combinatorial factor for possible choices
of the marked quartets.

## 2. Skew pairs and a physical multiplier

There are two skew pairs per quartet. Use their increasing
singular values $x_l$ with $x_{2j-1}=x_{2j}=\sqrt{v_j}$.
For any set $I$ of skew pairs let $q$ of its pairs have
$x_l\le w$, and let $h$ be the number with $x_l>w$.
Introduce just for the row estimate
$$
 \lambda(x)=
 \begin{cases}
 1& x\le w,\\
 \sqrt{a/x}&x>w .
 \end{cases}
$$
Then
$$
 \boxed{\displaystyle
 a^{q+h}\prod_{\substack{l\notin I\\\mathrm{skew\ pairs}}}x_l
 \le \sqrt{d_{\lfloor q/2\rfloor}(w)d_{\lceil q/2\rceil}(w)}
           \prod_{\substack{l\in I\\\mathrm{skew\ pairs}}}
                         \lambda(x_l)^2 .}                         \tag{4}
$$
Restore all high slots in the complementary product
by extracting their factors $a/x_l$. The largest
remaining product deletes the first $q$ skew pairs.
For even $q$ it is exactly $d_{q/2}(w)$ including the
factors of $a$. For odd $q$ the last deletion takes
one of two identical values. The result is the geometric
mean in (4), also zero if a zero pair remains.
In particular one low deletion costs
$\sqrt{p_0d_1(w)}$, whereas two can reach $d_1(w)$
on a charged stratum.

Use $\Pi_x$ for the spectral projection of $|D|$ at $x$
with full degeneracy. The corresponding row length obeys
$$
 \begin{aligned}
  \sum_{x\ {\rm singular\ values}}\lambda(x)^2\|\Pi_x\overline v\|^2
  &\le 2(a/w)\langle\overline v,B_t\overline v\rangle
                     +(a/t)\|v\|^2,\qquad t=e^{-b_0\beta}.
 \end{aligned}                                                       \tag{5}
$$
Indeed $w<t$ eventually and $B_t\ge1/2$ through $t$.
Under every $W_k$ in (2) the mean square length on the
left is bounded by $C(a/w)\ell^2\beta^{-\epsilon/8}$.
The same holds for densities proportional to
$\sqrt{d_j(w)d_{j+1}(w)}$ when the **integral** is divided
by $\sqrt{D_j(w)D_{j+1}(w)}$, by Cauchy–Schwarz with
the tested square on both sides. This last comparison
is a subprobability estimate. It does not divide by the
possibly much smaller integral of the geometric mean.

The distinction from the [low mark sum (3)](overlap_massless_visibility_dec13.md),
blob **ca086e01f04d37a84e73e96fae2f9d41ccf9fd98**,
is that (4) takes only the maximum weight. A sum over
minors must still pay for their actual exterior volumes.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
