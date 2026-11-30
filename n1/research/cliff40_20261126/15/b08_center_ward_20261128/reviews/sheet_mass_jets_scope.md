# Mass and stiffness derivatives of the restricted physical Ward integrals

Human operator Li Botao. Independent AI reviewer OpenAI Codex. Issue 149, cliff40-15, Wilson–Majorana B08.3. Input `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`. Use the cubic torus with $V=N^4$ sites, $3\mid N$, $\beta=4\log N/K$ at fixed $K>0$, and $-12/(25\beta)\le m\le1/2592$ in the physical cap. The event selecting [the maximizing increments](../physical_period/two_sheet_price.md) depends only on the fundamental links. Fix one measurable tie rule independent of mass and stiffness. Take the original vacuum or any of the original clover rows with the insertions fixed as functions of the fine links. At fixed finite lattice let $z,w$ shift respectively the bare mass and the stiffness. The finite-volume raw integrals over the full and selected sets are polynomials in $z$ and entire in $w$.

**Cost of a local mass insertion.** On each frozen fiber of a candidate pair of sheets, use the positive auxiliary matrix $A=D_m+dP$ and the lower bound $\operatorname{Re}A\ge H=\theta W+hI$ from the [conditional forest](../physical_period/conditional_angular_forest.md). Here $P$ selects sites of marked boxes, $d$ is their scalar bonus and $h\ge c/\beta$. The [positive-mass continuation and one-site heat bound](../physical_period/signed_temporal_decay.md) apply uniformly through the upper endpoint. In particular $\|H^{1/2}A^{-1}H^{1/2}\|\le1$ and the diagonal site blocks of $H^{-1}$ have norm at most a constant independent of $N,\beta$. For the skew table of auxiliary Wick contractions of any set of linear Grassmann rows, the square of its Pfaffian is its determinant. Factoring each table entry through the contraction $H^{1/2}A^{-1}H^{1/2}$ bounds its determinant by the product of the norms of all left and right Gram vectors. A unit row supported at a single site and its unitary charge conversion each have $H^{-1/2}$ norm at most a fixed constant. General unit rows cost at most $h^{-1/2}$. Taking the square root therefore costs a constant per local mass pair and at most $C\beta$ for two external unit rows, uniformly in the number of inserted pairs. The sheet profiles contribute also their actual norm product.

Each of the $6V$ original charge-pair monomials squares to zero. Expand the scalar shift $z$ on all sites and the removal $-d$ on the marked sites in the same auxiliary Wick integral. Terms reusing a Grassmann slot vanish. With $v$ marked sites the absolute majorant for a unit profile pair, in auxiliary vacuum units at that field, is
$$
 C\beta (1+C|z|)^{6V}(1+Cd)^{6v}.
$$
For the unmarked vacuum omit the external $C\beta$. The positive auxiliary expectation of the final factor is bounded uniformly on the frozen fibers by the joint defect estimates, and the auxiliary-to-original signed vacuum ratio is bounded on each fiber. This gives the same mass factor relative to the positive original *real* fiber vacuum. Every expansion here is an undivided Berezin coefficient. Original Pfaffian zeros are included.

**Two sheets at the real center.** The Wilson energy $E=\sum_{\text{Wilson plaquettes}}(1-\operatorname{tr}U_p/2)$ in the convention with action minimum zero satisfies $0\le E\le12V$. Thus the additional stiffness multiplier costs at most $e^{12V\max(0,-\operatorname{Re}w)}$. In the integral excluded by the maximizing rule, sum its pointwise indicator bound over the $3N\binom N2$ candidate pairs. Each deletion multiplier uses the *real* $\beta$ and becomes constant on the frozen fiber. After the preceding majorization, integration of this multiplier against the original fiber vacuum gives its signed two-sheet transfer ratio. Consequently, if $I$ is the raw observable integral and $I_{\max}$ its restriction, both at $(m+z,\beta+w)$, then
$$
 \frac{|I-I_{\max}|}{Z_m(\beta)}
 \le \operatorname{poly}(N,\beta)
 \left(\frac{\beta}{2I_1(\beta)}\right)^{2N^2}
 (1+C|z|)^{6V}e^{12V\max(0,-\operatorname{Re}w)}.
$$
The polynomial absorbs the pair count and the prescribed clover row norms. Omitting the deletion and the pair count gives the unrestricted absolute-integral bound with the same shift factors. It also bounds the restricted absolute integral. Thus telescoping a product of two independent histories retains one two-sheet factor, with both histories paying their shift factors.

For $|z|+\max(0,-\operatorname{Re}w)=o(\beta/N^2)$ the logarithm of all shift factors is $o(\beta N^2)$. The coefficient $-2$ is therefore preserved at speed $\beta N^2$, in units of the real vacuum or its square. For the two-history Ward products, division by the square of the real smaller Gram eigenvalue costs $e^{O(N+\log\beta)}$ by the [fixed-band estimate](full_current_fixed_band_scope.md). The finite-measure holomorphy argument here uses the mass- and stiffness-independent fine insertions.

If the mass offsets $z_x$ vary by site and the stiffness offsets $w_p$ by plaquette, the two absolute factors are bounded by
$$
 \prod_{x\;\mathrm{sites}}(1+C|z_x|)^6
 \exp\!\left(2\sum_{p\;\mathrm{plaquettes}}\max(0,-\operatorname{Re}w_p)\right).
$$
An unsummed derivative of order $a$ at a single site selects at most $6!/(6-a)!\le6^a$ ordered charge pairs for $0\le a\le6$ and vanishes for $a>6$. A derivative at a specified plaquette costs at most two. Hence raw derivatives at *specified positions* of total order $k$ cost at most $C^k$ beyond the original prefactor, uniformly over the placements. For two histories the mass slots per site double and the two energies per plaquette sum. The same bound with an enlarged constant follows. In fixed real vacuum units the upper rate $-2$ therefore holds for unsummed local derivatives up to $k=o(\beta N^2)$. Summation over all possible positions in homogeneous derivatives carries an additional volume cost.

**A larger stiffness range.** Keep the maximizing set fixed. For fixed $z$ write $M_z(s)$ for the integral of the absolute value of the mass-shifted raw integrand against $e^{-sE}$ on the excluded set. Take $|z|\le1$. The uniform Wilson matrix norm and the exterior power bound for two-row coefficients give $M_z(\beta/2)\le e^{CV} Z_{\rm g}(\beta/2)$, where $Z_{\rm g}$ is the pure Wilson integral. The [tree lower bound, open-chain upper bound and signed transfer comparison][pressure] give
$$
 \log\frac{Z_{\rm g}(\beta/2)}{Z_{\rm g}(\beta)}\le CV+CN^3\log\beta\le C'V,
 \qquad Z_m(\beta)\ge e^{-CV}Z_{\rm g}(\beta).
$$
If $t=\max(0,-\operatorname{Re}w)\le\beta/2$, Hölder on this positive absolute integral gives
$$
 \frac{M_z(\beta-t)}{Z_m(\beta)}
 \le \left[\frac{M_z(\beta)}{Z_m(\beta)}\right]^{1-2t/\beta}
       \exp(CVt/\beta).
$$
Thus the same $-2$ upper rate holds simultaneously for $|z|=o(\beta/N^2)$ and $t=o(\beta^2/N^2)$. The factor $1-2t/\beta$ tends to one and the added exponent is $o(\beta N^2)$. The identical interpolation on the unrestricted absolute integral supplies the other history.

**Derivatives of normalized integrals.** On a smaller bidisk, the moving physical and restricted divisors both admit uniform lower bounds. Expanding the nonconstant mass terms for the vacuum as above gives, with $Z=Z_m(\beta)$,
$$
 \frac{|Z_{m+z}(\beta+w)-Z|}{Z}
 \le C\left[(1+C|z|)^{6V}e^{12V|w|}-1\right].
$$
For the constant mass term use $|e^{-wE}-1|\le e^{12V|w|}-1$ and the real absolute-to-signed vacuum bound. For the other terms sum only nonempty mass-pair subsets. Take $|z|,|w|\le c_0/V$ with fixed $c_0>0$ sufficiently small. The left side is then at most $1/4$. The two-sheet estimate for the excluded vacuum gives $|Z_{\max}(m+z,\beta+w)|\ge Z/2$ throughout the same bidisk for large $N$. The quotient identity bounds the difference between $I/Z_{m+z}(\beta+w)$ and $I_{\max}/Z_{\max}(m+z,\beta+w)$ by the two-sheet factor times a polynomial, since both integrals in real vacuum units are polynomially bounded on this bidisk. The product identity gives the same conclusion for normalized two-history Ward products.

The pressure interpolation enlarges the available stiffness radius for these quotients. For $|z|\le c_0/V$ let $M_z$ now be the unrestricted absolute vacuum integral. The mass bound gives $Z/2\le |Z_{m+z}(\beta)|\le M_z(\beta)\le CZ$, and the half-stiffness endpoint above gives $M_z(\beta/2)/M_z(\beta)\le e^{CV}$. For $|w|\le\beta/2$,
$$
 |Z_{m+z}(\beta+w)-Z_{m+z}(\beta)|
 \le M_z(\beta-|w|)-M_z(\beta)
 \le M_z(\beta)\left[e^{CV|w|/\beta}-1\right].
$$
The first inequality uses $|e^{-wE}-1|\le e^{|w|E}-1$. Thus the zero-free argument works on $|z|\le c_0/V$, $|w|\le c_0\beta/V$ after reducing $c_0$.

For nonnegative derivative orders $p,q$, Cauchy's bidisk inequality adds the factor $p!q!(V/c_0)^{p+q}$. When $p+q=o(N^2)$ its logarithm is $O((p+q)\log N)=o(\beta N^2)$. Every such mixed derivative of the difference retains upper rate $-2$ at the real center. This holds for both raw differences in fixed real vacuum units and the differences of the genuinely normalized analytic observables. The final Gram eigenvalue divisor is evaluated at the real center after differentiation. The larger disks above concern raw integrals in real vacuum units.

I ran the [original symbolic Pfaffian replay](../physical_period/check_signed_temporal_decay.py). It passed the eight-slot row identity, two determinant borders and the nonzero cofactor at a singular endpoint. The cutoff-uniform derivative estimate uses the forest and the two-sheet transfer bound proved above. The signs needed for the Ward mass criterion remain open.

[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md
