# A square sum over all scales and roots in a single source

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [all cells (1)–(4)](overlap_joint_cells_dec24.md)
at **22dcaa8a36e9dc8f10b68af34491568026093c19**,
with the same positive exponential masses, all periods,
$G=mD_m^{-1}$, $G^\dagger G=GG^\dagger=B_t$ and
$\epsilon=10^{-8}$.

## 1. Coherent columns

At any ternary lattice width $n\le N/32$ take the
[original cells and paths](uv20_exact_blocking.md).
For a root $X$ use $v_{n,X}$ supported on its cell,
given by $n^{-2}R_x^Tf_{n,X}(x)$ with deterministic
complex data of Euclidean norm at most one in the
twelve slots at each site $x$. Use the same lift convention for all
widths, including the original signed translations.
For coefficients $w_{n,X}$ put
$$
 v=\sum_{\substack{n,X\\\mathrm{widths,\ roots}}} w_{n,X}v_{n,X},
 \qquad
             \sum_{\substack{n,X\\\mathrm{widths,\ roots}}}
                                      |w_{n,X}|^2\le1 .
$$
In particular data constant within each cell give arbitrary
counting $L^2$ combinations of the rows of the actual
averages $Q_n$. The weights are deterministic here.
Then
$$
 \boxed{\begin{aligned}
   \mathbb E_m\|G v\|^2
       &\le C\ell^2\beta^{-\epsilon/8},\\
   \left(\mathbb E_m\|v\|^p\right)^{1/p}
       &\le C\sqrt p\qquad(2\le p<\infty).
 \end{aligned}}                                                     \tag{1}
$$
The same estimates hold for conjugate columns and after
any fixed unitary spin action, in particular $C^{-1}$.
At one width the bound for the unrestricted physical $L^2$
test needs no count of meeting cells. Across widths the
square sum permits one and the same tag to have growing
sum of absolute scale norms.

For distinct roots the cross term of $B_t$ vanishes in
expectation. Indeed under a gauge transformation $g$ write
$O_x=\operatorname{Ad}(g_x)$ and $O$ for its action on
the fine space. The transformed column with the fine
$O$ removed has data $O_X^T f_{n,X}$. The transformed
spectral matrix is $O B_t O^T$. Integrating an independent
Haar rotation at either unmatched root gives zero, even if
that vertex lies on the other path. For the **same** root
the two rotations agree. Bounding every such pair just
by the single-cell estimate would lose the number of scales.

## 2. A common corner at two separated widths

Fix the same root and two widths $n\le b'$, suppressing
the root in the columns. The diagonal and all pairs obey
$$
 \mathbb E_m|\langle v_n,B_t v_{b'}\rangle|
          \le C\ell\beta^{-\epsilon/8}
$$
by positive Cauchy–Schwarz and cells (1).
Use this when $b'/n\le16\beta^4$ or $b'\le\beta^{50000}$.
In each row and each column these pairs number at most
$C\ell$. Their absolute matrix therefore has operator
norm at most $C\ell^2\beta^{-\epsilon/8}$ by the two
Schur sums.

For the remaining pairs with $b'\le e^{2B\beta}$ let
$l=\lfloor b'/\beta^4\rfloor$. In the large column keep
separately the first $4l$ layers in **all four axes**.
Its norm there is at most $(4l/b')^2$. Split the rest
into four disjoint parts by the first coordinate whose
offset is at least $4l$. In that axis translate the common
corner by $0,\ldots,l-1$ and take every transverse translation.
The smaller cell still ends before $2l$ and the part in
question starts at or beyond $4l$. Place length-$d$
buffers starting at $2l$ and $N/2$. Here $d<l$,
$b'+l<N/2$ and both exterior intervals have at least
$d$ slices. For the cross block of [cuts §3](overlap_joint_cut_dec24.md)
the retained rank $r$ satisfies
$$
         M=N^3l,\qquad \mathbb E_m r/M\le C\beta^4/b'.
$$
The two range projections may now be tested at **different**
widths on these same $M$ translates. Write
$$
 H_n=\ell^{30}\left(\frac{\delta}{1+\log n}+\eta+\beta^{-8}\right),
 \qquad
 \delta=\ell^K\beta^{-1/25},\quad \eta=\beta^{-56/25}.
$$
For either width at least $\beta^{10000}$ apply cells (3)
to its own translated list, including the indicated
deterministic restriction, at price $C H_n$ or $C H_{b'}$
in mean square. If $n<\beta^{10000}$ the deterministic
sum of outer products of the small columns has norm
at most $n^4$. In fact each is bounded by the site
projection of its support and a site belongs to at most
$n^4$ translated cells. Thus the small projected average
is at most $n^4\mathbb E_m r/M\le C\beta^{-8}$, since
$40000+4-50000<-8$.

Apply Cauchy–Schwarz **on the translations and fields
together**, using the two different prices. The norm
of the retained cross block is at most two. Signed
translation back to the original pair gives
$$
 \mathbb E_m|\langle v_n,B_t v_{b'}\rangle|
            \le C\left(\beta^{-8}+\sqrt{H_n H_{b'}}\right).         \tag{2}
$$
Since the ternary levels up to $e^{2B\beta}$ number at
most $C_B\beta$,
$$
 \sum_{\substack{n\le e^{2B\beta}\\\mathrm{ternary\ widths}}} H_n
      \le C_B\ell^{30}(\ell\delta+\beta\eta+\beta^{-7}).
$$
The majorant $\sqrt{H_n H_{b'}}$ has rank one on the
full square and norm equal to the displayed sum. Restricting
entries of a nonnegative majorant can only decrease the
bound against absolute coefficients. This gives a vanishing
operator norm at a power strictly stronger than in (1).

For $b'>e^{2B\beta}$ and $b'/n>16\beta^4$ put
$l=\lceil\sqrt{b'/t}\rceil$. Keep the part of the large
column inside the corner cube of side $n+l$ first.
Its norm is at most $C[(n/b')^2+(b't)^{-1}]$.
The rest is at cyclic distance at least $l$ from the
small cell. By cells §3 the absolute entry is bounded by
$$
              C\left[(n/b')^2+(b't)^{-1}
                                 +e^{-c\sqrt{b't}}\right].          \tag{3}
$$
The first term has both Schur sums bounded by $C\beta^{-8}$.
For the other terms the sum over all pairs costs at most
$$
  C\sum_{\substack{b'>e^{2B\beta}\\\mathrm{ternary\ widths}}}
             (1+\log b') (b't)^{-1}\le C_B\beta e^{-B\beta}.
$$
Thus there is no upper-period loss. Combining these bounds
at each root and summing against its own squared weights
proves the first part of (1).

## 3. Moments of the lifted row

At any fixed field average over independent site rotations
as in §1. With the unitary fine transformation removed, the
sum over a given root is a centered random vector in the
counting Hilbert space, independent over roots. Its squared
norm is bounded by
$$
 \begin{aligned}
 &\sum_{\substack{n,b'\\\mathrm{widths}}}
    |w_{n,X}w_{b',X}|
      \left(\frac{\min(n,b')}{\max(n,b')}\right)^2
 \le \frac54\sum_{\substack{n\\\mathrm{widths}}}|w_{n,X}|^2 .
 \end{aligned}
$$
Indeed on the overlap use the site bounds and the smaller
cell volume. The Schur sum is $1+2\sum_{k\ge1\ {\rm levels}}9^{-k}=5/4$.
For the norm of the full sum, its mean square is at most
$5/4$, and the sum of the squares of its single-rotation
oscillations is at most five. Revealing rotations successively
and applying the scalar bounded differences inequality
gives tail at most $e^{-2u^2/5}$ at $\sqrt{5/4}+u$ for
$u\ge0$. Integrating gives the second assertion in (1)
uniformly in the initial field, then gauge invariance
removes the independent rotations. This is a moment of
each prescribed combination. The supremum over combinations
inside the probability is a different test.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
