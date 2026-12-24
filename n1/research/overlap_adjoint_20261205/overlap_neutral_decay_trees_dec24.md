# The inverse curl and the powers at each connected order

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [jets (1)–(4)](overlap_neutral_decay_jets_dec24.md)
at **cbf22b5fbbf4ac3d849c9cdb8974d5a534e94ce5**.
Keep its comparison entries, derivatives and original
probability. Counts of entries and derivative orders
are fixed. Norms use any fixed finite $p\ge1$.

## 1. Width losses

Use the hard curl $B_C$ of [balls (1)](overlap_neutral_decay_balls_dec24.md)
and the coarse variation $J_C$ of the fine faces at $R_e$,
in both cases right-translating the output.
Write $K^0_{ij}=(B_C^*B_C)_{ij}$ and $(K^0)_{\rm inv}^{ij}$
for its inverse on real hard coordinates. At every coarse
array,
$$
   \sup_i\sum_{j\ \mathrm{hard\ coordinates}}
       e^{c d_b(i,j)/b^8}|(K^0)_{\rm inv}^{ij}|\le C b^{44}.         \tag{1}
$$
Use the geometric series in $1-K^0/24$, norm at most
$1-1/(24\cdot768b^8)$, with propagation at most two
cell steps per factor. This gives $Cb^8 e^{-c' d_b/b^8}$
per entry. Leave half the rate, and sum $C b^4$ coordinates
per cell against the exponential with cell sum $C b^{32}$.

For any two hard or coarse directions $u,v$, let $P_u,P_v$
denote the corresponding columns of $B_C$ or $J_C$.
With $\delta=\beta^{-\kappa/2}$,
$$
  \|\partial_u\partial_v S_s-P_u^*P_v\|_p
                      \le C_p b^6\delta e^{-c_p d_b(u,v)} .         \tag{2}
$$
For the gauge deficits the first variations differ from the
reference by at most $C\delta$ on each affected face when
its hard factors and its reference face are unmarked.
The ordered second variation of a face multiplies $1-U_p$
in the second derivative of the deficit. It also costs
$C\delta$ on this event. Use the bounded variations
elsewhere and [freeze (1)](overlap_neutral_decay_freeze_dec24.md)
in the bounded cell neighborhood. The affected faces number
at most $C b^4$ and require both locations nearby.
Every other term has the factor $\beta^{-1}$ and
the first bound of jets (1) at order two. This proves (2).

For $r\ge2$ let $L(r)=144(r-1)-80$ and set $L(1)=0$.
For a list $F_1,\ldots,F_r$ of jets §1 put
$D=\sum_{l\ \mathrm{entries}}d_{F_l}$ and let $D_*$
be the diameter of all its locations. The notation $D$
here counts powers of the width. Write $T$ for exactly
[the first-width recursion (3)](overlap_hard_correlations_trees_dec24.md),
blob **a06ee9f1e802987fd2d22beb3b9d487873621682**,
with $S_s$ as the differentiated action, the inverse (1),
and $E_c$ in the current original body. Thus $T(F)=E_c F$,
and for two arguments
$$
 T(F,G)=(E_c\partial_i F)(K^0)_{\rm inv}^{ij}(E_c\partial_j G).
$$
At every fixed order we obtain
$$
 \boxed{\begin{aligned}
   \|T(F_1,\ldots,F_r)\|_p
      &\le C b^{D+L(r)}e^{-c D_*/b^8},\\
   \|\beta^{r-1}\operatorname{cum}_c(F_1,\ldots,F_r)
                       -T(F_1,\ldots,F_r)\|_p
      &\le C b^{D+L(r)}\beta^{-\kappa/3}.
 \end{aligned}}                                                       \tag{3}
$$
The second line has no spatial weight. It will be combined
with a separate spatial bound on the **actual** derivatives.
The constants may depend on the fixed orders and $p$.

## 2. Reaching the power $r-1$

First prove the cumulant estimate without subtraction
or distance, with right side $C b^{D+L(r)}\beta^{-h_r}$
where $h_1=0$ and
$$
            h_r=\min(r-1,r/2+t)\qquad(r\ge2).
$$
At $t=0$ center the arguments using jets (1). Their cost
is at most $C b^{D+7r}\beta^{-r/2}$ by the moment expansion
and Hölder, and $7r\le L(r)$ for $r\ge2$. One-point
expectations use just the first line of jets (1).

Suppose the bound at $t$ holds for every fixed order and
finite exponent. We will prove it for $t+\kappa/3$.
Let $J=(2,\ldots,r)$ and expand the first argument by
jets (3) to $M=2r+2$. Constants disappear. The remainder
costs at most $C b^D(b^{10}/\sqrt\beta)^{2r+3}$ by the
absolute moment formula. Even after a further $b^{54}$
this is bounded by $C b^{D+L(r)}\beta^{1-r-1/2}$ since
$10(2r+3)+54-L(r)\le60$ and $b\le\beta^{\kappa/1000}$.

For order $q\ge2$ split the product of $q$ centered
coordinates inside the first argument into its $q$
labeled entries. By first-width recursion (2) use the
partitions of this split list together with $J$ for
which every block meets the split list. This is precisely
the condition that the cumulant partition is connected
after rejoining the product. Singletons vanish.
For $m$ blocks of sizes $l_1,\ldots,l_m$,
$$
 m\le q,\qquad
 \sum_{j\ \mathrm{blocks}} l_j=r-1+q,\qquad
 \sum_{j\ \mathrm{blocks}} L(l_j)-L(r)
                    =144(q-m)-80(m-1).
$$
Use jets (3) on the Taylor coefficient and Hölder on the
finite products of conditional quantities. Summing the
$q$ hard indices costs $b^{4q}$ by its fixed-rate decay,
with $b^q$ for the added derivatives. Thus the excess
over $b^{D+L(r)}$, allowing a further $b^{54}$ for
the linear solution below, is at most
$$
                 b^{54+5q+144(q-m)-80(m-1)}.                        \tag{4}
$$
If every block has $h_{l_j}=l_j-1$, their powers of
$\beta^{-1}$ sum to $r-1+q-m$. When $m=q$ the exponent
in (4) is $134-75q\le-16$. Otherwise (4) costs at most
$b^{208(q-m)}$, since $q\ge2$. This uses at most half
the spare power $q-m$. When at least one block uses
$l_j/2+t<l_j-1$, their exponents sum to at least
$r/2+t+(q-1)/2$. Again (4) costs at most $b^{208(q-1)}$
and leaves the required gain $\kappa/3$. These estimates
use only the preceding bounds, including at higher orders.

To solve for the linear term take $F_1=\partial_i S_s$
first. By jets (4) its cumulant equals insertions at
order $r-1$ times $\beta^{-1}$ up to the stated error.
For $r=2$ these are one-point expectations. For $r\ge3$
the power is at least $\min(r-1,r/2+t+1/2)$.
Differentiating one entry, applying (1) and reserving
five powers of $b$ for later use costs $b^{1+44+5}$,
covered by $L(r)-L(r-1)\ge64$. The error of jets (4)
absorbs every fixed power. For the linear term use (2)
and jets (3) to write
$$
  \|a_j(\partial_i S_s)-K^0_{ij}\|_p
      \le C b^6\delta e^{-c d_b(i,j)}.
$$
Indeed $b^{10}\beta^{-1/2}\le\delta$. In the product
of this difference with $\operatorname{cum}_c(X^j,F_J)$
use the preceding estimate at $t$. Summing $j$ costs
$b^4$. After (1) and the reserved $b^5$ the additional
factor is $b^{59}\delta\le\beta^{-\kappa/3}$.
The nonlinear terms and the remainder were estimated
with $54=5+44+5$ extra powers, for $\partial_i S_s$,
the inverse, and the reserve. Thus the new bound for
$\operatorname{cum}_c(X^i,F_J)$ holds with **five fewer**
powers of $b$ than $D+L(r)$.

For a general first argument the linear term now costs
$b^{d_{F_1}+1+4}$ times this improved bound, by the
coefficient decay. The other terms already meet the
new bound by (4). This proves the iteration. It is
simultaneous in all fixed orders, with constants changing
at each iteration. For each desired finite set of orders
finitely many iterations suffice to reach $h_r=r-1$.

## 3. Retaining the leading terms

With all required powers attained, repeat the calculation
scaled by $\beta^{r-1}$. Terms with $m<q$ cost at most
$C b^{D+L(r)}\beta^{-1/2}$ by (4), still allowing the
reserve in the linear solution. At $m=q$ each block has
one split coordinate and at least one label from $J$.
Hence $q\le r-1$ and the $q!$ ways to assign its labels
cancel the factorial. Replacing the Taylor coefficients
by the corresponding expected derivatives in jets (3)
costs the additional factor $b^{10}\beta^{-1/2}$.
For the force linear term use the comparison with $K^0$
already proved, with remaining factor $b^{59}\delta$.

The equations left after these replacements can be
written using $U^i(J)=T(X^i,F_J)$. With $J_l$ the blocks
of a partition in order of least label and the hats
denoting omission, they are
$$
 \begin{aligned}
 U^i(J)&=(K^0)_{\rm inv}^{ij}\left[
     \sum_{l\in J\ \mathrm{insertions}}
                 T(\partial_j F_l,F_{J\setminus\{l\}})
        \right.\\
 &\hspace{13mm}\left.-
   \sum_{\substack{\pi\ \mathrm{partitions\ of\ }J\\|\pi|\ge2}}
      (E_c\partial_j\partial_{i_1}\cdots\partial_{i_{|\pi|}}S_s)
         \prod_{l\ \mathrm{blocks\ of\ }\pi} U^{i_l}(J_l)\right],\\
 T(F_1,F_J)&=
    \sum_{\pi\ \mathrm{partitions\ of\ }J}
       (E_c\partial_{i_1}\cdots\partial_{i_{|\pi|}}F_1)
         \prod_{l\ \mathrm{blocks\ of\ }\pi} U^{i_l}(J_l).
 \end{aligned}                                                       \tag{5}
$$
In a subcall $J_l$ carries its own sublist of arguments.
All derivatives here are hard derivatives in the chart.
Equations (5) use only smaller orders in the first two
lines and the solved linear term in the third. Apply
induction in $r$ with the same five-power reserve for
the $U$ equation. The insertion estimate and (4) with
$m=q$ show that products of lower-order errors cost at
most $C b^{D+L(r)}\beta^{-\kappa/3}$ in the appropriate
equation, retaining the reserve for $U$. The same holds
for a single error by telescoping. This proves the second
line of (3).

For the size of (5) itself use exactly these width counts,
with (1) at the inverse and the first line of jets (1)
on each tensor. In each contraction the locations of
the factors are connected by the shared coordinates.
Their diameters therefore sum to at least the diameter
of all external locations. Reserve a sufficiently small
fraction of each exponent for $D_*/b^8$, shrinking the
rate at each fixed induction step. The remaining fixed
exponents at the expected derivatives still sum the
$q$ inserted coordinates at cost $C b^{4q}$ and the
inverse still sums at cost $C b^{44}$. This proves the
first line of (3), including the location of the output
of each $U$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
