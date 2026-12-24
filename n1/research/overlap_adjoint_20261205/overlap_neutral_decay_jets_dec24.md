# Hard derivatives with a local comparison and the original probability

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [derivatives (1)–(7)](overlap_neutral_decay_derivatives_dec24.md)
and [rotations (1)–(3)](overlap_neutral_decay_rotations_dec24.md)
through **ad85b80eef9a1e0a8e1c5b8bf21c6bf339595c6a**.
Assume [target (1)–(3)](overlap_neutral_decay_target_dec24.md).
In this note all orders and all finite moment exponents
are fixed before the cutoff and volume vary.

## 1. Which derivatives enter the calculation

Use $G_s,L_s,K_s$ of [scale (1)–(5)](overlap_growing_pins_scale_dec24.md)
and [locality §1](overlap_growing_pins_locality_dec24.md),
with no extra rows, $\Pi=0$, and with the sole change
that the comparison projection uses the face threshold
$2\tau$. This still gives the required $2^{-12}/b^2$
on unsplit cells for large $\beta$ by target (1).
The proof of scale (2)–(5) is unchanged. Write $B_s$
for the retained part of $K_s$, so
$$
 B_s=C'(1-t_b Q_b L_s^{-1}Q_b^T)/c_b .
$$
Use real hard coordinates $X^i$ and ordered coarse left
derivatives as in [first jets §2](overlap_hard_correlations_jets_dec24.md),
blob **3b6fefe814f2321726e79bc6d4e41b5d27955fe6**.
Hard coordinate labels include the link and a real unit
axis. Repeated opposite coordinate slots contract over
this real space. The area form in this chart has a
factor $(\sin|X_e|/|X_e|)^2$ per hard link.

For the next calculation use the functions
$$
 S_s=\sum_{p\ \mathrm{fine\ faces}} E_p
 -\beta^{-1}\left[
    \sum_{p\ \mathrm{fine\ faces}}\ell(U_p)
    +\log\operatorname{Pf}(CL_s)+
            \sum_{e\ \mathrm{hard\ links}}j(X_e)\right].
$$
Here $\ell$ is a smooth bounded continuation of $\log w$
from the region of deficit at most $s_*/4$ using a cutoff
below $s_*/2$, and $j$ is a smooth bounded continuation of
$2\log(\sin |X|/|X|)$ from $|X|\le1$.
In differentiating $K_s,S_s$ **hold the comparison projection
fixed** at the field of evaluation. No derivative of the
sharp comparison indicator is included. These functions
never replace the probability $f\,dU/Z$ of rotations §2.

Take entries $F$ and assign a nonnegative integer $d_F$
as follows, with $t$ the order of the indicated derivative.

| Entry | $d_F$ |
|---|---|
| $X^i$ | $0$ |
| Order $t\ge0$ derivative of an entry of $K_s$, its conjugate, or $D_m$ | $1+t$ |
| Order $t\ge1$ derivative of $S_s$ | $4+t$ |

Use also constant coordinate derivatives of $X^i$ with cost
zero in the exponent of $b$. Use the end cells and each
derivative location, or the coordinate cell, as the list $T$.
A further derivative costs at most one extra power of $b$.
Writing $d=d_b$, we have for every fixed $1\le p<\infty$
$$
 \begin{aligned}
 |F| &\le C b^{d_F}e^{-c\operatorname{diam} T},\\
 \|F-E_c F\|_p&\le C_p b^{d_F+7}\beta^{-1/2},\qquad
 \|X^i-E_c X^i\|_p\le C_p b^4\beta^{-1/2}.
 \end{aligned}                                                       \tag{1}
$$
Indeed derivatives of $L_s$ use the Wilson contour with
the original marked stencil norms, as in
[changes §1](overlap_neutral_decay_changes_dec24.md).
Every inverse costs $C b$ with a fixed exponential rate
in cell distance. A $t$-th derivative of the log Pfaffian
uses at most $t$ inverses and at most $12b^4$ slots per
trace block. Use the bounded external rows supported
in individual cells for $K_s$. Gauge terms have at most
$C b^4$ incident terms per derivative location.
The product rule and the fixed exponential sums give (1),
first line, also with further marks.

For the second line condition on [the paired data](overlap_neutral_decay_freeze_dec24.md).
A face touching a remaining variable can still change
its comparison indicator since $9\delta$ can exceed the chord
at $2\tau$. Use the **two actual histories** in this calculation. First apply the proof of
[action (1)](overlap_neutral_decay_action_dec24.md)
directly to $X^i$ with gradient one and bounded changes
at its own frozen cell. This gives the displayed $b^4$
bound. For the other entries compare the two actual
histories by the resolvent identity. Each difference
of a local stencil, including a differentiated one,
has norm bounded by $C$ times the largest local hard
coordinate increment, since $\exp X$ is smooth on the
closed radius-$\pi$ ball. In $L^p$ this costs at most
$C_p b^{4+4/p}/\sqrt\beta$ by the count of hard links.
Use a higher moment of order at least four so that this
is at most $C_p b^5/\sqrt\beta$. A change of comparison
projection in one cell requires a rough face in a bounded
cell neighborhood of that cell in one history, of
probability at most $C b^4 e^{-\beta^{3/4}}$ by
[integral (1)](overlap_growing_pins_integral_dec24.md).
Each difference therefore costs at most this same
$b^5/\sqrt\beta$ bound in fixed moments. The inverse
identity costs at most one further power of $b$ per
single insertion, and the free cells sum at fixed rate.
Use conditional Jensen. This proves the second line.

## 2. Comparison with the true first and second derivatives

For coarse derivatives up to order two replace the true $B$
by $B_s$ and the nonempty derivatives of $-\beta^{-1}\log f$
by those of $S_s$. For a hard derivative use the true
log density in the real chart, including its log Jacobian,
with the derivative cut off as in derivatives §1. Use
these same local coordinate cutoffs for hard derivatives of
$B$ in this comparison only. For any fixed product of
total order $k\le2$, the error in $L^{q_k}$ of derivatives
§1 is bounded by
$$
                            C e^{-c\beta^{1/32}} .                  \tag{2}
$$
One can take any fixed finite exponent for $k=0$.

To prove this, use the two-history data once more. If any
specified location is frozen in the pair, the probability
is at most $C e^{-c\beta^{1/32}}$ by freeze (2).
All products have the higher moments of derivatives (1)
or the deterministic bounds in (1) above, including the
cutoff Jacobian. Thus this case costs (2). On the
complement every specified location has height zero.
All local hard charts and collar functions at the marks
agree with their true counterparts, by the bounds on
unmarked faces and links. In each inverse difference
insert the extra $b^{-1}$ projection between the two
inverses. Every chain now visits a marked location or
end of height zero and a projected cell. Use
[derivatives (3)](overlap_neutral_decay_derivatives_dec24.md)
with $H=0$ for the height argument on the true inverses
and scale (2)–(5) on the others. This gives a fixed
exponential from a specified location to the projected
cell, with only polynomial costs in $b$. Sum over the
possible projected cells using their single-cell rough
probability just proved. Products are handled by telescoping.
This proves (2) without any assertion about inverse moments
of independent fine tags.

## 3. Taylor expansion at a second actual endpoint

Put $Y^i=X^i-E_c X^i$. For each fixed $M\ge1$,
$$
 \begin{aligned}
 F&=a_0(F)+
  \sum_{\substack{1\le q\le M\\\mathrm{Taylor\ orders}}}
       \frac{a_{i_1\ldots i_q}(F)}{q!}Y^{i_1}\cdots Y^{i_q}
        +R_M(F),\\
 \|R_M(F)\|_p&\le C b^{d_F}
               (b^{10}/\sqrt\beta)^{M+1},\\
 \|a_{i_1\ldots i_q}(F)-E_c\partial_{i_1}\cdots\partial_{i_q}F\|_p
    &\le C b^{d_F+q+10}\beta^{-1/2}
                    e^{-c\operatorname{diam}(T\cup\{i_1,\ldots,i_q\})}.
 \end{aligned}                                                       \tag{3}
$$
The coefficients are coarse-measurable. Use also the last
line at $q=0$. In particular the coefficients themselves
have the same decay with prefactor $C b^{d_F+q}$.

Here is the calculation. For the second history $X'$ use
$\Delta X=X-X'$. Expand at $X'$ by the finite identity
$$
       A^{-1}=A'^{-1}-A'^{-1}(A-A')A^{-1}
$$
in each inverse, iterating until total order $M+1$ in
increments, or until all inverse factors are at $X'$.
Apply the corresponding formula on the Wilson contours.
In a changed stencil first use the product rule and Taylor
formula in individual hard coordinates, stopping a term
as soon as total order $M+1$ is reached. A still unexpanded
difference of a smooth stencil has a single increment by
the mean value formula for the individual hop. For a
changed comparison projection keep that term as an error.
Its marked-cell probability above and the exponential
sums bound it by $C_{M,p} b^{C_M}e^{-c_p\beta^{3/4}}$:
no other change needs a smallness factor in this term.
The original chain always has a specified end or derivative.

In every other term, one extra increment costs at most
one additional inverse factor $Cb$, at most $C b^4$
choices of hard coordinate per cell, and $C_p b^4/\sqrt\beta$
for the increment in any fixed moment. All marked locations
are joined by the chains, with fixed rates for fixed order,
so their free cell sums cost a constant. A local face
term uses these same bounds or smaller ones. Hölder
therefore bounds the order-$M+1$ terms as asserted.
For the lower orders the inverse identity gives exactly
the formal derivatives at $X'$ with the projection held
fixed there. Average over $X'$ conditional on $X$ and
the coarse links. Substitute $\Delta X=Y-Y'$ to obtain
the same coefficients as in first jets §3,
$$
 a_{i_1\ldots i_q}(F)=
 \sum_{\substack{0\le l\le M-q\\\mathrm{additional\ orders}}}
 \frac{(-1)^l}{l!}\,
 E_c\!\left[(\partial_{i_1}\cdots\partial_{i_q}
                    \partial_{j_1}\cdots\partial_{j_l}F)
                            Y^{j_1}\cdots Y^{j_l}\right].
$$
The $l\ge1$ terms cost at most $C b^{d_F+q}
(b^9/\sqrt\beta)^l$ after summing the $l$ hard coordinates
and reserving half the fixed-order rate for the other
locations. This proves (3).

## 4. An integration identity without a boundary at a pin switch

For fixed $r\ge2$, in every fixed finite $L^p$ of the
coarse marginal, one has
$$
 \begin{aligned}
 &\operatorname{cum}_c(\partial_i S_s,F_2,\ldots,F_r)
 -\beta^{-1}
  \sum_{\substack{2\le l\le r\\\mathrm{insertions}}}
    \operatorname{cum}_c(\partial_i F_l,F_2,\ldots,
                                \widehat{F_l},\ldots,F_r)\\
 &\hspace{40mm}= \mathcal E_i,\qquad
                      \|\mathcal E_i\|_p\le C e^{-c\beta^{1/32}} .
 \end{aligned}                                                       \tag{4}
$$
The hat omits that argument. First prove the identity
with products and $p=1$. In the $i$-th real hard
coordinate integrate by parts with a smooth cutoff
supported at $|X_e|<1/2$ and equal to one for
$|X_e|\le1/4$. Multiply also by one smooth face cutoff
on each incident face, equal to one through deficit
$\tau$ and zero from $3\tau/2$ on. These cutoffs
eliminate every possible switch of the comparison
indicator under this differentiation. An unaffected
face is constant in the differentiated coordinate.
Where the cutoffs are nonzero the ordinary derivative
therefore agrees with the formal one. The differentiated
cutoff terms are bounded by $C(1+\tau^{-1})$ and
supported on the union of an exceptional hard-link
event and the incident rough events. The probability
is at most $C e^{-c\beta^{3/4}}$ by freeze (1) and
integral (1). The integration uses the true density
including its chart Jacobian, smoothly extended by zero
across the support boundary. All comparison functions
and their needed derivatives are bounded there at fixed
volume by the same gap and inverse bounds. At a zero
of the density its first derivative is zero.

Remove the cutoffs using these probabilities, (1) and
rotations (3), then use (2) for the true log derivative.
This proves the product identity with the error in (4)
in $L^1$. Its two comparison sides are bounded pointwise
in the coarse variables by fixed powers of $b$ by (1).
Interpolation gives every fixed finite moment with a
decreased exponential rate. To obtain (4) multiply by
the formal exponential of the entries with commuting
parameters and divide the differentiated integral by
its scalar-one conditional series. The finite coefficient
of the product of the parameters gives the cumulants
displayed above. The finite sums of products of the
errors satisfy the same bound by (1). This derivation
never differentiates the probability defined by a
comparison determinant.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
