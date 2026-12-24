# Gauge stiffness and the connected output in the same measure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [trees (1)–(5)](overlap_neutral_decay_trees_dec24.md)
at **326301e310ebaf2279bf765c5ff4096bbe71bcde**.
Use the actual $\mathcal Z,W_J$ in
[derivatives (6)–(7)](overlap_neutral_decay_derivatives_dec24.md)
throughout [target (1)–(3)](overlap_neutral_decay_target_dec24.md).
Write $I$ for a list of $k=0,1,2$ ordered coarse left
derivatives, $D_*$ for the diameter in $d=d_b$ of all
external locations including those derivatives. Use the
exponents $q_k$ of derivatives §1.

## 1. The coarse curl

For $B_C,J_C$ of trees §1 and $B_{\rm coarse}$ the
right-translated differential of the coarse faces, set
$$
       P_C=J_C^*[1-B_C(K^0)_{\rm inv} B_C^*]J_C .
$$
For two ordered coarse directions $u,v$ at individual links,
$$
 \boxed{\begin{aligned}
 \|-\beta^{-1}\partial_u\partial_v\log\mathcal Z-(P_C)_{uv}\|_{17/16}
     &\le C b^{74}\beta^{-\kappa/4} e^{-c d(u,v)/b^8},\\
 \frac{b^2}{1+18432 b^8}B_{\rm coarse}^*B_{\rm coarse}
     &\le P_C\le b^2 B_{\rm coarse}^*B_{\rm coarse}.
 \end{aligned}}                                                       \tag{1}
$$
In particular summing the norm in the first line over $v$
with half its exponential as a weight costs at most
$C b^{106}\beta^{-\kappa/4}\le C\beta^{-18\kappa/125}$.
The sum over the covered widths still tends to zero.

Indeed (7) of derivatives divided by $-\beta$ is, up
to an error of norm at most $C e^{-c\beta^{1/32}}$,
$$
       E_c\partial_u\partial_v S_s
                   -\beta\operatorname{Cov}_c(\partial_u S_s,
                                                     \partial_v S_s).
$$
Use [jets (2)](overlap_neutral_decay_jets_dec24.md) on
the conditional moments. For a product of conditional
first moments use Hölder with $17/8$ on both factors.
Polynomial factors are absorbed in the exponential.
By trees (3) the covariance term including $\beta$ differs
from $T(\partial_u S_s,\partial_v S_s)$ by at most
$C b^{10+64}\beta^{-\kappa/3}$. Apply trees (2) to the
coarse Hessian and the two mixed Hessians in this $T$.
The latter replacement costs at most $C b^{60}\delta$
by two $b^6$ bounds, one fixed-rate sum over hard coordinates
at cost $b^4$ and one inverse row at cost $b^{44}$.
This leaves precisely $(P_C)_{uv}$. Thus before requesting
spatial decay the error is bounded by
$C b^{74}\beta^{-\kappa/3}$. A second bound is
$C\beta^{80} e^{-c d(u,v)/b^8}$ by derivatives (6) and
the same inverse row estimate for $P_C$. Interpolate
with weight $\kappa/[12(80+\kappa/3)]$ on this second
bound to obtain (1).

For the deterministic inequalities minimize
$\|B_CY+J_Cv\|^2$ over real hard variations $Y$.
The column $J_Cv$ is supported on the doubly crossing
fine faces, with $b^2$ transverse copies of each coarse
curl. Use subscripts $1,0$ for these faces and the others.
Then [balls (1)](overlap_neutral_decay_balls_dec24.md)
gives
$$
 \begin{aligned}
 b\|B_{\rm coarse}v\|&=\|J_Cv\|\\
 &\le\|(B_CY+J_Cv)_1\|+
       \sqrt{24\cdot768 b^8}\|(B_CY+J_Cv)_0\|.
 \end{aligned}
$$
Cauchy–Schwarz gives the lower bound after minimization,
and $Y=0$ gives the upper. At identity links the lower
constant improves to $b^{-2}$ by summing the $b^2$
oriented constituent fine curls on each coarse face.
Their interiors cancel and the perimeter is fixed, and
the lists of fine faces of different coarse faces are
disjoint. This extends [the first-width comparison §3](overlap_hard_correlations_flat_dec24.md),
blob **6af452b4ec05358ffb42c5bec23a1a5c2bc5d08a**.
The first line of (1) concerns the actual marginal with
no imposed coarse collar.

## 2. The interaction at each fixed order

For $n=2r\ge2$ and a list $J$ of $n$ retained slots,
define the following evaluation of the coefficient
$\partial_I W_J$. In [action (3)](overlap_neutral_decay_action_dec24.md)
use the signed matching formula. Apply the ordered
derivative rule of derivatives §3. In each resulting
cumulant use the comparison entries $B_s$ and their
indicated derivatives. For each of its $l$ extra
arguments formed from a derivative of $\log f$ use the
same derivative of $S_s$. Use $(-1)^l T$ on the resulting
list, with no powers of $\beta$. Denote the sum by
$T_{I,J}$. Thus for $k=0$ at four slots it equals
$$
  T((B_s)_{12},(B_s)_{34})-T((B_s)_{13},(B_s)_{24})
                              +T((B_s)_{14},(B_s)_{23}).
$$
At fixed $r,k$ set $H(r,k)=r+5k+L(r+k)$ using trees §1.
Then
$$
 \boxed{\begin{aligned}
    \|T_{I,J}\|_{q_k}
        &\le C_{r} b^{H(r,k)} e^{-c_r D_*/b^8},\\
    \|\beta^{r-1}\partial_I W_J-T_{I,J}\|_{q_k}
        &\le C_{r} b^{H(r,k)}\beta^{-\kappa/4}
                                             e^{-c_r D_*/b^8}.
 \end{aligned}}                                                       \tag{2}
$$
For $k=0$ allow any fixed finite exponent with constants
depending on it. For a specified term the number of
arguments is $r+l$ with $0\le l\le k$. Their width counts
add to $r+4l+k\le r+5k$. By jets (2), replacing the actual
entries before scaling by the comparison entries with
the factor $(-\beta)^l$ costs an exponentially small
error in the stated norm. For products of moments use the
same telescoping and Hölder as for (1), choosing sufficiently
high moments at order zero, and using the higher exponents
of derivatives (1) on unchanged positive orders when needed.
For example a replaced order-zero factor can use $64$
alongside one remaining order-two factor in $9/8$.
Apply trees (3) to each resulting comparison cumulant.
The factor $\beta^{r-1+l}$ is exactly the scale in that
formula. This proves the first line and the second line
without spatial decay at exponent $\kappa/3$.
The second bound on that error before interpolation
is $C_r b^{H(r,k)}\beta^{r+80}e^{-c_r D_*/b^8}$
by derivatives (6) or action (2) at $k=0$.
Use weight $\kappa/[12(r+80+\kappa/3)]$ on it.
This gives (2), also for the unsubtracted quadratic.

## 3. Free positions through growing degree with both derivatives

At a fixed first retained slot $u$ take $J=(u,J')$ as
in action §3. Sum also over all ordered choices of the
$k$ locations and unit coordinate axes of $I$.
There is a common $c>0$ such that for every even
$4\le n\le\beta^{1/1000}$ and $k=0,1,2$,
$$
 \boxed{\displaystyle
 \sup_u\sum_{\substack{J',I\\\mathrm{slot\ lists\ and\ directions}}}
       e^{c D_*/((n+2)b^8)}\|\partial_I W_J\|_{q_k}
                          \le (C\beta^{-1/16})^n .}                 \tag{3}
$$
Use (2) for $2\le r<16$. Summing the $2r+k-1$
other locations costs $C_r b^{32(2r+k-1)}$ by the
diameter as in action (4). The resulting power is
$$
 \beta^{1-r} b^{H(r,k)+32(2r+k-1)}
                   \le\beta^{-r/8}
$$
since $H(r,k)+32(2r+k-1)\le209r+106$ and
$\kappa/1000<1/320000$. Decrease $c$ to cover these
finitely many orders.

For $r\ge16$ each term of derivatives §3 has at least
$r-2$ undifferentiated original entries. Center $r-2$
of them, using invariance of the conditional cumulant.
Use Hölder in every conditional product and over the
remaining conditional moments. The positive-order
factors together cost at most $C\beta^3$ in $p_k$ of
derivatives §1 by the sharpened [rotations (3)](overlap_neutral_decay_rotations_dec24.md),
with $\infty$ at order zero. The centered entries can
each use exponent $64r$ since
$1/q_k-1/p_k\ge1/64$. Formally use on each conditional
moment the exponent with reciprocal equal to the sum
of the chosen reciprocals of its entries, then apply
Jensen. By action (1), $64r\le\beta^{1/64}$ eventually
in this range. Counting the derivative choices, partitions
and matchings as for derivatives (6), we get
$$
         \|\partial_I W_J\|_{q_k}
               \le C^n n!\,\beta^3(r b^8/\sqrt\beta)^{r-2}.
$$
Combine with derivatives (6), or action (2) when $k=0$,
using weight $1/100$ on the spatial bound. Convert the
increasing free list to ordered slots to cancel $(n-1)!$
and sum all the free locations. Up to $C^n$ this costs
at most
$$
       n\,\beta^4(r b^8/\sqrt\beta)^{99(r-2)/100}
                        (n^8 b^{32})^{2r+1}.
$$
Here $r b^8/\sqrt\beta\le\beta^{-49/100}$,
$n^8 b^{32}\le\beta^{9/1000}$ and $n\le\beta^{1/1000}$.
The total exponent is at most
$4+1/1000-4851(r-2)/10000+9(2r+1)/1000\le-r/8$
for $r\ge16$. This proves (3).

Thus every fixed per-slot radius works for this sum of
higher interactions over the covered degrees, derivatives
and widths, with their actual hard integrals. The quadratic
response has (2) separately, and the gauge Hessian has (1).
The bounds do not provide a small remainder at every
degree in an unrestricted extensive norm, or a stiffness
renormalization condition at a fixed physical scale.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
