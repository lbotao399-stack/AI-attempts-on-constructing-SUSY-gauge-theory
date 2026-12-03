# A small Wilson singular value in each orientation of the original current

Use the two positive measures defined by the positive and negative parts of the original fixed-probe two-history Ward integrand $F$ in the [orientation comparison][odds]. Denote their normalized probabilities by $\Pr_+$ and $\Pr_-$. Fix $C_0,\alpha>0$, let $d=C_0N^{-\alpha}$, and take $-d\le m\le d/2$ in the original cap and $\beta=4\log N$. Let $\sigma_{\min}(D_m)$ be the smallest singular value in the first history. There are constants $0<\eta<1$, $C>c>0$, independent of $N,m$ and of the coefficients of a nonzero numerator–denominator contrast, such that on all sufficiently large admitted periods,
$$
 e^{-C N^{\min(4,2\alpha)}\log N}
 \le\Pr_\pm\{\sigma_{\min}(D_m)\le(1-\eta)d\}
 \le e^{-c N^{\min(4,2\alpha)}\log N}.                               \tag{1}
$$
The same holds with the two histories interchanged.

To see the upper bound, take a normalized right singular vector in the event. The real part of its Wilson expectation is at most $(1-\eta)d$ by Cauchy–Schwarz. Subtracting $m\ge-d$ gives a Wilson kinetic Rayleigh quotient at most $(2-\eta)d$. The spin-independent Wilson term therefore has a color eigenvalue at most $2d$. The [marked four-dimensional lower-tail estimate][kinetic] bounds its probability under $|F|$ by the upper exponential in (1). Its conditional link-degree constant is independent of the coefficients of a linear combination of the two Ward marks.

For the lower bound with $\alpha<2$ use the [charged spinor and link balls][trial] in a single cube of side $\lceil K/\sqrt d\rceil$. For $\alpha\ge2$ use the whole-torus fields of the same proof. Forcing the same balls still suffices for the small singular value regardless of the second history. The stereographic one-link lower bound applies directly to the scalar polynomial $F$ with its exterior fixed. Its degree is fixed. Iterating this bound gives the lower exponential under $|F|$, including both action factors, with the same power of $N$ as for the clipped vacuum.

Finally the event depends only on adjoint links. Every local fundamental center transformation in the [fixed-probe sign comparison][center] preserves it. One may multiply that proof's weights by the event indicator before performing its center changes of variables. With $K=1+3N^{112}+N^{-112}/12$, the mass of each orientation on the event is at least $1/K$ times the total absolute mass there. The same inequality holds on the whole space. Thus for this event $B$,
$$
 K^{-1}\Pr_{|F|}(B)\le\Pr_\pm(B)\le K\Pr_{|F|}(B).
$$
The polynomial factor is absorbed in the two exponential rates for every fixed $\alpha>0$. Both orientations therefore contain genuine low singular values at this cost. The probabilities in (1) concern the two separate positive integrals. Their difference requires the relative normalization of the two orientations in the [mass-sign test][odds].

[odds]: retained_ward_odds.md
[trial]: localized_clipped_excess.md
[kinetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/marked_kinetic_lower_tail.md
[center]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/fixed_probe_ward_center_signs.md
