# Differentiating the hard integral at its actual fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, C17 and B08.5. Operator Li Botao.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [covariance (1)](overlap_hard_correlations_covariance_dec24.md)
and its dependencies through **e6a4c55758f4d9d13c14c24729adc21162d8fa9d**.
The direct arbitrary-coarse curl bound in §1 was suggested
and independently checked by OpenAI Codex GPT-6 /root/heat_audit.
The argument below uses that strengthening.

## 1. The signed curl without the comparison diagonal

Use $B_C$ of [the ball calculation §2](overlap_hard_correlations_good_dec24.md).
In fact **all** the interchange faces of each hard word
have $R_p=1$ for arbitrary prescribed coarse links.
Every intermediate word uses the coordinate counts of
$r$ plus one step in direction $\mu$. At most one count
can reach three. A face in an interchange can therefore
cross at most one coarse direction. Reference transports
on its opposite crossing edges are identical, with
opposite traversal, proving the assertion. At the
reference the conjugator derivatives in that proof
thus vanish. All remaining conjugations and inversions
are isometries on the real Lie algebra. The same
length-weighted column count 192 in
[curl (2)–(4)](../joint65_20261211/overlap_joint_covariance_20261212.md)
applies with the actual transports. Consequently, using
the real unit sphere metric for the comparison of forms,
$$
             \boxed{\displaystyle
      \tfrac1{192}\,1\le B_C^*B_C\le24\,1 .}                         \tag{1}
$$
The upper bound uses four sides per face and six faces
per edge. This is a statement about the hard columns
only. The coarse array need not be flat. The inverse
is exponentially local by the geometric series in
$1-B_C^*B_C/24$ of norm at most $4607/4608$, with
propagation at most two coarse steps per factor.

## 2. Which derivatives are used

Use real components $X^i$ of the hard logarithms in
orthonormal sphere coordinates, with $i$ indexing
the hard link and its Lie coordinate. Write $\partial_i$
for the corresponding derivative. Repeated upper and
lower coordinate slots contract over this real space.
Denote the form in (1) by $K_{ij}^0$, its inverse by
$(K^0)^{ij}_{\rm inv}$. The superscript zero distinguishes
this curl product from the augmented comparison in the
ball calculation. Coarse derivatives use ordered unit
left rotations keeping $X$ fixed. The scalar with
density proportional to $e^{-\beta S}$ in these real
coordinates is
$$
 S=\sum_{p\ {\rm fine\ faces}} E_p-
   \frac1\beta\left[
     \sum_{p\ {\rm fine\ faces}}\log w(U_p)+\mathcal L+
     2\sum_{e\ {\rm hard\ links}}\log(\sin|X_e|/|X_e|)\right],
 \qquad
 \mathcal L=\tfrac12\operatorname{Re}\operatorname{Tr}\log L_m .
$$
The omitted constants are independent of both $X$
and the coarse links. No rescaling of the action in
the measure is made.

Consider the following functions $F$, with their listed
cells as locations. Repeating a location is allowed.

* $X^i$ with its cell.
* Any entry of the joint exponent matrix $B$ of
  [kernels §1](overlap_hard_correlations_kernels_dec24.md)
  in tree frames, or of $G_m,D_m$, with both ends.
* Any nonempty ordered hard and coarse derivative of $S$,
  with the derivative cells.

Include every fixed number of further hard and coarse
derivatives, with all their locations. Every set of
locations is nonempty. Fixed local linear combinations
are allowed term by term. Write $T$ for a function's
locations, and use a cell also for the cell of its
coordinate. For each fixed order and $1\le p<\infty$,
$$
 \boxed{\begin{aligned}
 \|F\|_p&\le C_p e^{-c_p\operatorname{diam}T},\\
 \|F-E_cF\|_p&\le C_p\beta^{-1/2}e^{-c_p\operatorname{diam}T},\\
 \|\partial_i\partial_j S-K_{ij}^0\|_p
            &\le C_p\delta e^{-c_p d(i,j)},\qquad
                          \delta=\beta^{-\kappa/2}.
 \end{aligned}}                                                       \tag{2}
$$
Here $\kappa$ is fixed in [masks §1](overlap_hard_correlations_masks_dec24.md).
Indeed kernels (1)–(2) give the deterministic bounds on
smooth entries and log determinant derivatives with
oscillation weights
$C\exp[-c\operatorname{diam}(T\cup\{x\})]$ in cell $x$.
The local Haar terms have bounded derivatives.
For the plaquette terms use covariance §3, including
all singular pieces, and the bounded incidence of the
marked faces. Covariance (1) and the row sums prove the
second line. For the last line the Wilson Hessian on
each incident face is the product of its two first
variations plus a term carrying $1-U_p$. Outside a mark
in a bounded neighborhood its difference from the
reference curl product costs $C\delta$ as in balls §2.
On the exceptional event use boundedness of that
Hessian and masks (5). The other terms already cost
$C_p\beta^{-1}e^{-c_p d(i,j)}$.

For any fixed product of these functions, the product
rule and the cutoff expansion of covariance §3 give
the same spatial weights summed over the factors,
with the product of their individual diameter decays
at a possibly smaller exponent. In particular
covariance (1) between two such products costs
$C_p e^{-c_p d(T_1,T_2)}$ when $T_1,T_2$ are the
respective unions of their locations. A separate
coarse-measurable factor with bounded moments of every
fixed order can be pulled outside and treated by Hölder.

## 3. Taylor coefficients from two actual histories

Use $Y^i=X^i-E_c X^i$. For each integer $M\ge1$, there
are symmetric coarse-measurable coefficients with
$$
 \begin{aligned}
 F&=a_0(F)+
   \sum_{\substack{1\le q\le M\\\mathrm{Taylor\ orders}}}
   \frac1{q!}a_{i_1\ldots i_q}(F)Y^{i_1}\cdots Y^{i_q}
                  +R_M(F),\\
 \|R_M(F)\|_p&\le C_{M,p}\beta^{-(M+1)/2},\\
 \|a_{i_1\ldots i_q}(F)-E_c\partial_{i_1}\cdots\partial_{i_q}F\|_p
  &\le C_{M,p}\beta^{-1/2}
             e^{-c_{M,p}\operatorname{diam}(T\cup\{i_1,\ldots,i_q\})}.
 \end{aligned}                                                       \tag{3}
$$
Use the last line also at $q=0$. In particular the coefficients
themselves have the displayed spatial bounds without
$\beta^{-1/2}$. This procedure never evaluates the sign
at the conditional mean field.

Draw a second history $X'$ at the same coarse links and
write $\Delta X=X-X'$. The second line of (2) gives
$\|\Delta X^i\|_p\le C_p/\sqrt\beta$. Expand to degree
$M$ at $X'$ with this increment. For genuinely local
smooth functions of a fixed number of logarithms with
bounded derivatives on the chart the error has the
second bound of (3) by Taylor's formula and Hölder.
Continue the collar functions by the cutoff of covariance
§3 here only for the expansion. The discarded values
and every fixed derivative at either endpoint have
$L^p$ cost at most $C_p e^{-c_p\beta^{2/3}}$ by masks
(1), including products with the bounded increment.

For the resolvent terms let $\mathcal R$ be the resolvent
at one of the two contours of kernels §2 and $\mathcal R'$
its value at $X'$. For the corresponding matrices $K$
at $X$ and $K'$ at $X'$ put $\Delta K=K-K'$. Use
$$
 \mathcal R=
 \sum_{\substack{0\le l\le M\\\mathrm{resolvent\ orders}}}
       (\mathcal R'\Delta K)^l\mathcal R'
       +(\mathcal R'\Delta K)^{M+1}\mathcal R .
$$
First use this for $H$, Taylor expanding each changed
hop locally, then for $L_m$, whose increment is the
contour integral of the first difference with the
constant spin factors. An unexpanded difference can
always be written with one increment by the resolvent
identity and the single-hop mean value formula. In
the finite products for all marked entries expand
also the marked hops, which are smooth local functions
of the hard logarithms. Terms of degree through $M$
are precisely the derivatives at $X'$ by the formal
inverse identity there. Every remainder contains at
least $M+1$ coordinate increments, counting powers
in a single-hop remainder. Each chain joins all
changed cells and the original marks or ends, with
uniform exponential kernels at the two endpoints.
For a log trace at least one original derivative
anchors the chain. Sum the intervening cells by the
exponential row sums, using Hölder at the fixed total
number of increments for the norm bound. This proves
the same remainder estimate across sectors without
a differentiable path in the admitted set.

Finally take the conditional average over $X'$ alone.
In the polynomial part substitute $\Delta X=Y-Y'$.
The coefficient of order $q$ is
$$
 a_{i_1\ldots i_q}(F)=
 \sum_{\substack{0\le l\le M-q\\\mathrm{additional\ orders}}}
 \frac{(-1)^l}{l!} E_c\left[
    (\partial_{i_1}\cdots\partial_{i_q}\partial_{j_1}
                 \cdots\partial_{j_l} F)Y^{j_1}\cdots Y^{j_l}\right].
$$
By (2), Hölder and the exponential sums the terms with
$l>0$ satisfy the last bound of (3). Indeed a fixed
number of additional positions within diameter $r$
has only polynomial growth in $r$. This proves (3).

## 4. Exact differentiated identity

Write $\operatorname{cum}_c$ for joint cumulants in the
actual conditional law, using ordinary commuting test
parameters and derivatives of the log moment series
at zero. Only the finite jets of this series are used.
For $r\ge2$ we have
$$
 \boxed{\displaystyle
 \operatorname{cum}_c(\partial_i S,F_2,\ldots,F_r)=
 \beta^{-1}
 \sum_{\substack{2\le j\le r\\\mathrm{insertions}}}
 \operatorname{cum}_c(\partial_i F_j,F_2,\ldots,
                              \widehat{F_j},\ldots,F_r).}           \tag{4}
$$
A hat omits that argument. Multiply the density by
the formal exponential of the tests, integrate its
derivative in $X^i$, divide the resulting identity by
the formal integral and differentiate once per test.
This gives (4) with a positive sign. At each fixed
cutoff the original support lies strictly inside the
hard logarithm chart. The vanishing exponential of
the collar dominates every inverse margin power on
its boundary. In the interior the overlap has a
uniform sign gap and $L_m$ is strictly accretive.
Thus every fixed differentiated integrand extends by
zero with zero boundary term. The same justification
allows coarse differentiation at positive fibers with
$X$ fixed, before taking the relevant cumulants.
No integrability of an exponential of a singular
log derivative is used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
