# The connected expansion at each fixed order after hard integration

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, C17 and B08.5. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the differentiated integral (1)–(4)](overlap_hard_correlations_jets_dec24.md)
at **3d4bd00bda6c360cb78a9449d5f815f0d6483e33**.
All entries below are in the tree frame and all expectations
use the original first lifted body. Take the functions
$F_1,\ldots,F_r$ of §2 there, with the diameter $D_*$ of
the union of their locations. Include repeated entries.
Put $\epsilon=\kappa/2$, so the previous $\delta=\beta^{-\epsilon}$.
For all fixed $r\ge1$, derivative orders and $1\le p<\infty$,
$$
 \boxed{\displaystyle
   \|\operatorname{cum}_c(F_1,\ldots,F_r)\|_p
                 \le C_{r,p}\beta^{1-r}e^{-c_{r,p}D_*}.}           \tag{1}
$$
We give the leading coefficient with an additional
$\beta^{-\epsilon/2}$ in the error. The constants can
depend on the derivative orders. The decay rate in
(1) is allowed to depend on $r$.

## 1. Connected partitions

First there is an exponential bound without the coupling
factor. For $r=1$ this is jets (2). For $r\ge2$ and $D_*>0$
join two functions when a pair of their locations has
distance less than $D_*/(4r)$. If one function already
has diameter at least $D_*/(4r)$ use its own diameter
bound in every product of moments. Otherwise this graph
is disconnected, since a path through all $r$ vertices
has at most $r-1$ joins and $r$ internal diameters.
Separate it into two nonempty lists without joins across.
In every joint moment replace the moment by the product
of its restrictions to the two lists. The resulting
cumulant vanishes, since the formal moment series for
independent lists factors. Each replacement error is a
covariance between the two products, exponentially small
by jets §2. Apply Hölder to the other moments. This
proves the preliminary bound, including $D_*=0$ by
the individual moment estimates.

Here is the partition identity needed for the powers
of $\beta$. Write $J=\{2,\ldots,r\}$, $F_J$ for the
corresponding argument list. In the cumulant with
$Y^{i_1}\cdots Y^{i_q}$ as first argument, split this
product into $q$ labeled positions, leaving the other
arguments single. Then
$$
 \operatorname{cum}_c(Y^{i_1}\cdots Y^{i_q},F_J)
   =\sum_{\substack{\pi\ {\rm partitions\ of\ the\ split\ list}\\
                     \mathrm{each\ block\ meets\ the\ }Y\mathrm{\ list}}}
               \prod_{A\in\pi\ {\rm blocks}}\operatorname{cum}_c(A).
                                                                    \tag{2}
$$
Indeed expand moments of the split entries into
partitions of cumulants, obtained by exponentiating
their formal log. Join positions that had belonged
to the same product. Grouping by connected components
of this join yields the moment expansion of the original
arguments. Its one-component term is the cumulant,
by triangular inversion. A block missing the split
product would be a separate component. Conversely all
blocks meeting the product are joined through it.
A singleton $Y$ has zero mean.

## 2. Improving the moment powers

First suppress the exponential in (1). At any fixed $r\ge2$
centering all arguments and using jets (2) proves the
bound $C_{r,p}\beta^{-r/2}$. Suppose simultaneously at
every fixed order $l\ge2$ the saving exponent is
$$
                 h_l=\min(l-1,l/2+t)
$$
for some $t\ge0$. Constants are allowed to change at
each fixed order and iteration. We will obtain the same
statement with $t+\epsilon$.

Expand the first argument of an $r$-argument cumulant by
jets (3) with $M=2r+2$. The constant disappears. The
remainder costs $C_{r,p}\beta^{-(M+1)/2}$ by the finite
moment expansion, conditional Jensen and Hölder. For
each $q\ge2$ apply (2). If every surviving block has
the exponent $|A|-1$, the sum of exponents is
$r-1+q-|\pi|\ge r-1$. Otherwise one block contributes
$|A|/2+t$ and all others at least $|A|/2$. This gives
at least $(r+q-1)/2+t\ge r/2+t+1/2$. The sums over the
$q$ coordinates are bounded without a volume factor by
the coefficient decay in jets (3). These steps use only
fixed higher moments at the preceding iteration.

Apply this expansion first to $F_1=\partial_i S$.
The left side given by jets (4) has saving at least
$\min(r-1,r/2+t+1/2)$, including $r=2$ by the bounded
one-point term. The linear Taylor term differs from
$$
              K^0_{ij}\operatorname{cum}_c(X^j,F_J)
$$
by at most $C_{r,p}\beta^{-h_r-\epsilon}$ in $L^p$,
since jets (2)–(3) give a factor
$C_p\beta^{-\epsilon}e^{-c_p d(i,j)}$ on the difference
of coefficients. Thus this product has saving exponent
at least $\min(r-1,r/2+t+\epsilon)$. Invert $K^0$ by
the deterministic exponential row bound of jets (1),
valid at every coarse field. This improves the bound on
$\operatorname{cum}_c(X^i,F_J)$ as claimed. Return to
the expansion for a general $F_1$ and use this new
bound in its linear term. This completes the iteration.
Starting at $t=0$ a finite number of iterations suffices
for each desired order. The inverse here always acts
on a fixed hard space with the same prescribed coarse
links, independently of all random Taylor coefficients.

## 3. Leading tensors

The coefficients below are coarse-measurable. Their inputs
are actual expected derivatives and the transported curl
inverse. They do not require an identified classical
minimizer. Write $T(F_1,\ldots,F_r)$ for the leading
coefficient of the cumulant multiplied by $\beta^{r-1}$.
Set $T(F)=E_c F$. For nonempty $J$, define recursively
$$
 \begin{aligned}
 U^i(J)&=(K^0)^{ij}_{\rm inv}\left[
   \sum_{\substack{l\in J\\\mathrm{insertions}}}
                    T(\partial_j F_l,F_{J\setminus\{l\}})\right.\\
 &\qquad\left.-
   \sum_{\substack{\pi\ {\rm partitions\ of\ }J\\|\pi|\ge2}}
   (E_c\partial_j\partial_{i_1}\cdots\partial_{i_{|\pi|}}S)
             \prod_{\substack{1\le l\le|\pi|\\\mathrm{blocks}}}
                   U^{i_l}(J_l)\right],\\
 T(F_1,F_J)&=
   \sum_{\pi\ {\rm partitions\ of\ }J}
    (E_c\partial_{i_1}\cdots\partial_{i_{|\pi|}} F_1)
           \prod_{\substack{1\le l\le|\pi|\\\mathrm{blocks}}}
                     U^{i_l}(J_l).
 \end{aligned}                                                       \tag{3}
$$
$J_l$ lists the blocks of $\pi$ in order of least label.
In a subcall the input arguments are those of that
sublist. The derivative positions are symmetric in the
real hard coordinates. In particular $T(X^i,F_J)=U^i(J)$.
Different choices of first argument are permitted, with
the comparison below for each choice.

To verify (3), return to the expansion of §2 with the
improved exponents $l-1$ now available at every required
order. In (2) any partition with fewer than $q$ blocks
costs $C_{r,p}\beta^{-r}$ or less. With exactly $q$
blocks, every block contains one $Y$ and at least one
other entry. Thus $q\le r-1$. Assigning the $q$ labels
to these blocks cancels the Taylor factorial exactly.
A $Y$ can be replaced by $X$ in each such cumulant.
Replace $a_{i_1\ldots i_q}$ by the expected derivative
by jets (3), at cost $C_{r,p}\beta^{1-r-1/2}$.
For $\partial_j S$ replace its linear coefficient further
by $K^0$ at cost $C_{r,p}\beta^{1-r-\epsilon}$. Solving
jets (4) gives the first recursion, with the second
line there subtracted. With the already solved linear
term this gives the last recursion. Induction in $r$,
using the same spatially summable coefficient and inverse
bounds as in §2, gives
$$
        \|\beta^{r-1}\operatorname{cum}_c(F_1,F_J)-
                           T(F_1,F_J)\|_p\le C_{r,p}\beta^{-\epsilon}.
$$
At $r=2$ this reads
$$
       T(F,G)=(E_c\partial_iF)(K^0)^{ij}_{\rm inv}(E_c\partial_jG).
                                                                    \tag{4}
$$
The form contracts the two derivatives bilinearly, with no
conjugation unless one of the original functions is conjugated.

## 4. Summability of the error

Every tensor in (3) has exponential decay in the diameter
of all its external locations, including the coordinate
of an output slot. Indeed each summand is a connected
tree of tensors. At an expected derivative use jets (2)
on *all* its locations and at the inverse use jets (1).
The sum of the diameters of the factors controls the
external diameter because contracted coordinates are
shared. Keep half the exponential for this estimate.
The rest sums all internal coordinates uniformly:
each factor of fixed arity can distribute its remaining
exponential along a star through its locations with
exponent divided by its arity. Use a spanning tree
of the resulting connected graph, rooted at one
external location, and the bounded exponential row
sums. Hölder at fixed higher orders justifies the
same calculation in $L^p$.

For the unscaled error we therefore have both
$C_{r,p}\beta^{1-r-\epsilon}$ and $C_{r,p}e^{-c_{r,p}D_*}$,
the latter by §1. Take the geometric interpolation with
weight $\epsilon/[2(r-1+\epsilon)]$ on the spatial
bound when $r\ge2$. This proves
$$
 \boxed{\displaystyle
 \|\operatorname{cum}_c(F_1,\ldots,F_r)
         -\beta^{1-r}T(F_1,\ldots,F_r)\|_p
        \le C_{r,p}\beta^{1-r-\epsilon/2} e^{-c'_{r,p}D_*}.}        \tag{5}
$$
It proves (1) as well. Thus fixing one external cell and
summing all others with a sufficiently small exponential
weight still gives the same power, at every fixed order.
The recursion uses the original coarse marginal at every
order. A pointwise inverse of its observed log Hessian
was never assumed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
