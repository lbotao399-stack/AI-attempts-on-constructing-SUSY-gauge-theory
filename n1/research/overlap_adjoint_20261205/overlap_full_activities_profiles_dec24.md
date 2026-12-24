# Absolute profile bounds on the same massless marginal

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 at C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [sources (1)–(5)](overlap_full_activities_sources_dec24.md)
at **75291b3ccf0d55c7fa68f46fda6d69af423faaa1**.
The estimates here sum the free site centers of smeared fields.
We specify which scalar is used in each norm.

## 1. A square sum instead of an absolute sum of slot radii

Take $b=3,9$, $0\le m\le1$. At fixed original links $U$
integrate the normalized kernels and all fields before the
last field $\chi_b$. Use independent linear tags at each
earlier width, including $\lambda$ at width one. Write
$\mathcal P$ for the resulting polynomial **including**
$c_b^{6V_b}$ and without the gauge measure. Its scalar at
zero tags and zero retained field is
$$
   T_b=c_b^{6V_b}\operatorname{Pf}(C L_b),\qquad
   L_b=D_m+(bc_b)^{-1} Q_b^T Q_b.
$$
Keep $d\mu_\beta$ for the unnormalized gauge product with
probability Haar. For each slot $u$ in the list of tags
and retained fields let $r_u\ge0$. For an ordered subset
$J$ use $[\theta_J]$ for its coefficient in this list in
the original order. Then
$$
 \boxed{\displaystyle
 \frac{\displaystyle
   \sum_{J\ \mathrm{ordered\ subsets}}
   \left(\prod_{u\in J\ \mathrm{slots}}r_u\right)
          \int |[\theta_J]\mathcal P|\,d\mu_\beta}
      {\displaystyle\int T_b\,d\mu_\beta}
     \le \exp\!\left(C
             \sum_{u\ \mathrm{slots}}r_u^2\right).}                 \tag{1}
$$
Here ordered subsets count each subset once.
The numerator can use total variation after pushing to
any gauge products, or keep any bounded gauge spectator
of modulus at most one. The bound is uniform in the
periods, mass, spacing and number of slots. The constants
can use the upper width nine.

First omit the intermediate tags. Use [distance (1)](overlap_growing_pins_distance_dec24.md),
blob **1b8de7fe05863fe442e135bba4015dd988c29929**,
at $P=0,M=\varnothing$ there. The prefactor is common.
At degree $2l$ the coefficient bound is $C^{2l}$ times
the maximum over perfect pairings of products of
$W_{uv}=\exp[-c d(u,v)/b^2]$.
Replace the maximum by the sum. Sum over all distinct
slots by first taking all ordered $2l$-tuples and
dividing by $(2l)!$. Drop distinctness in the positive
sum for a fixed pairing. The bound becomes
$$
         \frac{C^{2l}}{2^l l!}
        \left(\sum_{u,v\ \mathrm{slots}}r_u W_{uv} r_v\right)^l .
$$
At most 24 such slots occur at a fine site. Both sums
of the symmetric matrix $W$ are bounded by
$24(1+2/(e^{c/81}-1))^4$ by summing over shortest
coordinate displacements. The square sum follows by
$2r_u r_v\le r_u^2+r_v^2$. Odd total degrees vanish.
This proves (1) in this case, including all histories
where the scalar is zero but a coefficient survives.

## 2. An intermediate field without an independent copy of its noise

For $b=9$ let $Q'$ be the second average, so $Q_9=Q'Q_3$.
In the product of the two kernels complete the square in
$\chi_3$ while holding $\lambda,\chi_9$ fixed. The
conditional center and the negative of the ordered
centered covariance are respectively
$$
 \begin{aligned}
    &3^{-1/2} Q_3\lambda+
             \frac{\sqrt3}{4}Q'^T(\chi_9-Q_9\lambda/3),\\
    &\tfrac13(1-Q'^T Q'/4)C_3^{-1}.
 \end{aligned}                                                       \tag{2}
$$
Indeed the precision before $C_3$ is $3+Q'^T Q'$,
with inverse $(1-Q'^T Q'/4)/3$ by coisometry.
The linear term from $\chi_9$ gives the stated center.
Integrating the square with no tags gives exactly $K_9$.
With tags (2) inserts its linear mean and its positive
left-source quadratic. No division by $T_9$ occurs.

At a fine tag add the corresponding linear combination
of intermediate tags from the $\lambda$ part of (2).
The remaining factors are an exponential bilinear
in intermediate tags and $\chi_9$ and the quadratic
in intermediate tags. The matrices in these substitutions
even after taking entrywise suprema in $U$ have bounded
absolute row and column sums. Indeed a nonzero entry
has modulus bounded by a fixed number and both endpoints
lie in one width-nine cell. Thus the square sum of the
new fine radii is at most $C$ times the original square
sum. The absolute exponent norms of the two other factors
are bounded by the same expression using $2xy\le x^2+y^2$.
Use the coefficient triangle inequality before the
integral. This proves (1) also with all intermediate
tags. A further factor $\exp(\eta_b^T\chi_b)$ has
the same estimate using both sets of radii.

More generally substitute linear combinations of odd
tags in any of these slots, including $\chi_b$. For
the slot $u$ use as $r_u$ the sum of the new radii
times the absolute suprema of their coefficients there.
This gives (1) with those radii, by multilinearity.
In particular for ordinary physical rows at widths $h$
through $b$ take test data $f_{p,h}$ for tag $p$, of
radius $r_p$, satisfying
$$
 \sum_{p\ \mathrm{tags}} r_p
   \left(\sum_{\substack{h\le b\\\mathrm{ternary\ widths}}}
               (ah)^4\|f_{p,h}\|_2^2\right)^{1/2}\le R .
$$
The norm inside is counting over sites, spin and color.
By the triangle inequality the ordinary slots contribute
at most $9a R^2$ to the square sum because each multiplier
is $(ah)^{5/2}$. Data with gauge dependence can use the
same test on their componentwise envelopes. A fixed
number of bounded finite-range transports has bounded
absolute row and column sums. At retained field radii
with square sum at most $S^2$, (1) therefore costs at
most $\exp[C(S^2+aR^2)]$. The cost above degree $l$
in any of these tags gains $2^{-l}$ on doubling their
radii in the bound. In particular the estimate allows
the sum of the slot radii to diverge.

## 3. Equations as translations and the vacuum comparison

At fixed $U$, include the original equation exponent
$\xi^T F D_m\lambda$ and its subtraction in sources (2).
Set $s=C^{-1}F^T\xi$. Change the original variable from
$\lambda$ to $\lambda+s$ in that integral, and at every
intermediate integration change $\chi_h$ to
$\chi_h+h^{-1/2}Q_h s$. The new microscopic exponent
is untagged in $\xi$, since
$$
   s^T CD_m=-\xi^T F D_m,\qquad
   \tfrac12s^T CD_m s+\xi^T F D_m s
                         =\tfrac12\xi^T F D_m C^{-1}F^T\xi .
$$
Each earlier kernel is unchanged. In the last kernel
the retained argument becomes $\chi_b-b^{-1/2}Q_b s$.
Every earlier ordinary linear tag has the extra value
on the indicated displacement. Equivalently evaluate
the entire marked output at $\chi_b+b^{-1/2}Q_b s$,
**including** its final ordinary tag exponential.
The result is the output without the equation tags
times the mixed exponential with upper entries
$$
                 v_p^T C^{-1} v_q,\qquad
       v_p=\sum_{\substack{h\le b\\\mathrm{ternary\ widths}}}
                                     (ah)^2 Q_h^T f_{p,h} .         \tag{3}
$$
Here $p$ is an equation and $q$ an ordinary tag.
The sign is from restoring equation-first order.
For general spectators the same change evaluates each
word on the shifted fields, giving all contact derivatives.
This argument is polynomial and works on every kernel.

Let the equation list have the same physical test budget
$R$ as the ordinary list. By coisometry and at most three
levels the norm of the mixed exponent is at most $3R^2$.
Thus (1) for the translated argument costs
$\exp[C(S^2+aR^2)+3R^2]$. Keep a link-dependent
translation **inside** the gauge integral. In the
untranslated argument the exact inverse translation is
required. The column $b^{-1/2}Q_b s$ can cost
$C a^{-1/2}R$ in counting norm, and (1) would then
permit an exponential in $R^2/a$. We do not use that
as a uniform estimate. Local coefficients of the raw
density instead obey sources (1)–(3).

Finally integrate the last field. The translation
disappears by Berezin invariance. Every coefficient with
equal numbers of equation and ordinary tags is given
by (3) alone times $\operatorname{Pf}(CD_m)$.
More equations give zero. This supplies the entire
balanced sum at most $e^{3R^2}$ in units
$$
                  Z_m=\int \operatorname{Pf}(CD_m)\,d\mu_\beta
$$
even at zero and with bounded gauge spectators.
At $a/\sqrt{1+\log\beta}\le m\le a$ all remaining
degrees together obey [joint series (1)](overlap_joint_series_dec24.md),
blob **a0905175548316b285741d9b75c450abaca3c71d**,
for its stated physical profiles. In particular the
full elementary series in units $Z_m$ costs at most
$C_R$ and its difference from the exact mixed and noise
exponential is bounded by $C_R\beta^{-10^{-8}/32}$,
including spectral variation of the fine ordinary pairs.
This uses the same configuration, source powers,
equation subtraction and shared noises through both
steps. It applies before closing the gauge fibers by
[joint fibers (1)](overlap_joint_fibers_dec24.md).
At $m=0$ an ordinary surplus after all remaining fermion
integrations can still saturate zero modes. Its unrestricted
bound in units $Z_0$ does not follow by replacing the
denominator of (1) by $Z_0$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
