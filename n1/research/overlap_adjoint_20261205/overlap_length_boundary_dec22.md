# Boundary response of a prescribed half from an average over internal lengths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **dfedeae326fea9ebc0d8294d55fd7dffab122008**.

Use the [mass increment (1)–(6)](overlap_length_increment_dec22.md)
at **e89afb5c6ebfb9432b2d71ce90383c3a39896674**. In particular
$\rho$ is a translation and time reflection invariant probability
of relative entropy at most $A=N^3$ against the original thermal
one-Majorana probability at $m\in[0,1]$. Keep the smooth gauge
product, the original antiperiodic time and periodic spatial spin,
$N=32\cdot3^i$, $V=N^4$ and $\beta/\log N$ bounded above and
away from zero. Take
$$
 \ell=1+\log\beta,\quad s=\ell^{33}\beta^{-3/2},\quad
 \tau=s^{1/4},\quad d=\lceil\beta^{3/4}\rceil,\quad
 u_0=\sqrt{\log\beta/\beta},\quad \theta=u_0^{12/7}.
$$

For an interval $Y$ of length greater than $2d$ denote by
$W^{(d)}_{Y,m}$ the direct sum of the two outer single-end
compressions of the responses (1) of its two length-$d$ ends.
It acts on the same spectral boundary space as $W_{Y,m}$.
For any finite-rank matrix $B$ put
$$
     n_h(B)=\sum_{j\ {\rm singular\ slots}}\min(1,e^h\sigma_j(B)).
$$
This charges one per direction above $e^{-h}$ and the **sum**
of all smaller singular values in units $e^{-h}$. For a prescribed
interval $X$ of length $N/2$ and some absolute $c>0$ we prove
$$
 \boxed{\displaystyle
     \mathbb E_\rho n_{c\tau d}(W_{X,m}-W^{(d)}_{X,m})
                    \le C A\tau^3
           =C A\ell^{99/4}\beta^{-9/8}=o(A/\beta).}                 \tag{1}
$$
This is a bound on removal of the middle in the actual reflected
response. It leaves the two end intervals random.

## 1. Transmission across each end

For a length-$d$ strip $J$, either order of its distinct end
projections $P_1,P_2$ satisfies, for an absolute $c_1>0$,
$$
 \mathbb E_\rho\#\{\sigma(P_1 W_{J,m}P_2)>e^{-c_1\tau d}\}
                                      \le C A\tau^3 .               \tag{2}
$$
Here are the scale changes in
[transmitted volume (3)–(6)](overlap_transmitted_volume_dec22.md).
The exponential conjugation $S$ on both legs of the Hermitian
dilation of $b_{J,m}$ has exponent $c_0\tau$ per step.
The amplified projection at $|x|\le u_0$ has rank $r$ and
norm at most $e^{h_0}$, $h_0=c_0\tau(d-1)$, with
$\mathbb E_\rho r\le C A d u_0^4$ by reflected bands.
Use the same $f(x)=\tau^6/(x^2+\tau^2)^3$, conjugated inverse
identity and singular-product bound. The trace of $f$ and
the sum of $-\log(1-f(x))$ over $|x|>u_0$ each have expectation
at most $C A d\tau^4$, since $u_0\le\tau$ and the dyadic
count at $v\ge u_0$ is at most $C A d v^4$ in expectation.
The contribution to the log bound of the conjugated projection
is at most $C(1+h_0)r$. Thus retaining inverse norm through
$e^{h_0/4}$ in the auxiliary matrix of that proof costs, including
the removed subspace,
$$
 C A(d\tau^4/h_0+d u_0^4)\le C A\tau^3 .
$$
Indeed $d u_0^4\le 2\beta^{-5/4}\ell^2$ eventually.
The remaining transmission norm is at most
$C\tau^{-1}e^{-3h_0/4}$. This proves (2) by decreasing $c_1$.
The same argument at reversed weights uses the adjoint
conjugation. Bounds on inverse norms of the deleted subspaces
are unnecessary.

## 2. The increasing length sum

Write $M=N/2$ and let $\mathcal K$ contain every integer
$k$ in $[M/3,2M/3]$. Thus $M-k$ has the same range.
Choose $k$ uniformly from $\mathcal K$, independently of the
links, and take $Y$ of length $k$ with a prescribed start or
end. In the next three displays the expectation includes $k$.
Take $h=c_1\tau d/4$. Then $h\ge40\ell$ eventually. For
$l_j=\mathbb E_\rho L(J)$ at any fixed length $j$, translation
invariance and the original seam rule make the start immaterial.
Apply mass increment (4) to the cut at both ends of $Y$:
$$
 \begin{aligned}
 \frac h2\mathbb E_{\rho,k} q_h(Y)
   &\le\frac1{|\mathcal K|}
        \sum_{\substack{k\in\mathcal K\\{\rm interval\ lengths}}}
                         (l_k-l_{k-2d})+C A\theta\ell\\
   &\le \frac{2d}{|\mathcal K|}C V s+C A\theta\ell .
 \end{aligned}                                                       \tag{3}
$$
Indeed precisely the largest $2d$ positive endpoint terms
survive, with the smallest $2d$ negative terms discarded by
nonnegativity. By $|\mathcal K|\ge c N$,
$$
 \mathbb E_{\rho,k} q_h(Y)\le
 C A\left(s/\tau+\frac{\theta\ell}{\tau d}\right)\le C A\tau^3 .
$$
For the second term one needs $\theta\ell\le C d s$.
The ratio is bounded by $C\beta^{-3/28}\ell^{13/7-33}$.
In contrast, an isolated $C A$ inverse log bound at this
depth would give $C A/(\tau d)$, exceeding the desired
scale by the diverging factor $1/(d s)$.

We claim
$$
 \mathbb E_{\rho,k} n_h(W_{Y,m}-W^{(d)}_{Y,m})\le C A\tau^3 .         \tag{4}
$$
Use the three pieces of $Y$ in mass increment §2, suppress
the mass, and take $U$ to be the outer selector. By
[comparison of ends (4)](overlap_frequency_ends_dec20.md)
we have $R=U+B_1 P$ with $\|B_1\|\le C e^{-c'd}$ and
$$
 W_Y=R\mathcal W R^\dagger
       -R\mathcal W P G^{-1} L_1 P\mathcal W R^\dagger ,
      \qquad W^{(d)}_Y=U\mathcal W U^\dagger .                       \tag{5}
$$
This is the ordinary inverse update with $G$ on the inner
ends. The change of the first term costs
$C e^{-c'd}\|\mathcal W\|_1$ in trace norm. The two blocks
of $U\mathcal W P$ between distinct ends are exactly (2).
Hence in $R\mathcal W P$ discard their large directions,
leaving norm at most $C e^{-4h}$. In $G^{-1}$ discard exactly
the $q_h(Y)$ directions to leave norm at most $e^h$.
The subtracted term now has trace norm at most
$C e^{-3h}\|\mathcal W\|_1$. Replacing one factor at a time
costs the sum of the discarded ranks. For any decomposition
$B=B_1+B_2$, interlacing gives
$n_h(B)\le\operatorname{rank} B_1+e^h\|B_2\|_1$.
Use $\mathbb E_{\rho,k}\|\mathcal W\|_1\le C A$ and (2)–(3)
to obtain (4). A small operator norm multiplied by the full
four-dimensional rank would not justify this estimate.

## 3. The last cut is inside the prescribed half

Divide $X$ after $k$ slices into $Y_1,Y_2$ of lengths $k,M-k$.
Both comparisons (4) hold in this common experiment, since
one start and one end are fixed. No independence between
the two responses is used. Now $P$ selects the two sides of
this **one** interior cut. Formula (5) with two pieces and
$R=U+B_1P$ still gives $W_X$ in its first equality, with
$\|B_1\|\le C e^{-c'N}$ after decreasing $c'$. Indeed the
doubled Wilson stencil change in comparison of ends §1 uses
only the two sides of the single cut and both copies.
Every path to the outer endpoints in the joined double has
length at least $M/3-1$ from that cut.

Replace $\mathcal W$ in the interior compression by the direct
sum of $W^{(d)}_{Y_i}$ for the two pieces. By (4) the error
is a matrix of expected rank at most $C A\tau^3$ plus a matrix
of norm at most $e^{-h}$ and expected trace norm at most
$C A\tau^3 e^{-h}$. This is the singular split at $e^{-h}$
for each block. On the interior space the replacement now uses
only the two adjacent $d$-slice blocks at the cut. Let
$G_{\rm short}$ be their join using the actual reflected union
of length $2d$. By the last multiplier comparison in mass
increment §3, $G-G_{\rm short}$ is a matrix of expected rank
at most $C A\tau^3$ plus one of norm at most $C(e^{-h}+e^{-c'd})$.
The factor bounded here by contractivity is the compressed
short response.

By mass increment (3) on that union,
$G_{\rm short}^{-1}$ is bounded by $C/u_0$ outside expected
rank $C A d u_0^4\le C A\tau^3$. Indeed apply reflected
bands (2) at $u_0$ to the **joined** block $b$ of length $2d$.
Singular interlacing therefore gives
$$
       \mathbb E_{\rho,k}\#\{\sigma(G)<\beta^{-2}\}
                                           \le C A\tau^3 .          \tag{6}
$$
Both perturbation norms above are smaller than $c u_0/2$
eventually. There has been no comparison of two potentially
large uncompressed inverses.

In (5) for $X$ the direct sum of the two replacements has
zero outer-to-inner block. Thus $R\mathcal W P$ costs norm
$C e^{-h}$ outside expected rank $C A\tau^3$. Use (6) to
keep inverse norm at most $\beta^2$. The remaining subtraction
has expected trace norm at most $C A\beta^2 e^{-h}$. The outer
compression of the two replacements is exactly $W_X^{(d)}$,
independent of $k$. In the first term of (5) the row correction
costs $C e^{-c'N}\|\mathcal W\|_1$ and (4) supplies the same
rank and trace errors for replacing the outer blocks.
Apply the interlacing inequality after (5) with $h/2$. Its
left side now depends on the given $X$ and field alone,
so the average over $k$ disappears. This proves (1).
In particular it gives
$\mathbb E_\rho\|W_{X,m}-W^{(d)}_{X,m}\|_1\le C A\tau^3$
by contractivity of both terms. Nothing has been averaged
over the position of the prescribed half.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
