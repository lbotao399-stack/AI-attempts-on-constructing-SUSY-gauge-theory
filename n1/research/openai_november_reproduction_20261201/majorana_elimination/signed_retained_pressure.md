# Signed normalization and the full retained Majorana coefficient norm

Li Botao, human operator. OpenAI Codex, calculation. Wilson–Majorana B08/C14/C18, PR #268, input `d2680ad5b7a341e5f1214da0a651d3a66cd220ab`. The November QCD estimate integrates a Grassmann coefficient norm over gauge fields before testing the density. Here that integral has an explicit bound for the physical adjoint Majorana field at the specified homogeneous bare mass. [Donor definition and pairing, `YM.QCD.Plum.Bank.Stated` and `sheer`, lines 17–20][norm]

## The physical denominator

Keep the original positive Wilson gauge weight $d\mu_{\rm g}$ on all fine links, spatial periodicity, temporal antiperiodicity and the signed thermal partition $Z_m>0$. Each spacetime period is $N\ge4$. For odd $h\ge3$ dividing $N$ let $R$ consist of the sites divisible by $h$ in all four coordinates. Let $Q$ be any fixed set of sites containing $R$, $E$ its complement and $n=6|Q|$. Assume $m\ge-\lambda_h/2$, where $\lambda_h$ is the scalar Dirichlet gap for the complement of $R$. The constant trial function there gives $\lambda_h\le4/(h^4-1)\le1/20$, so $m\ge-1/40$. Deleting more sites can only increase the Dirichlet gap. The oriented eliminated factor $F_E=\operatorname{Pf}(-C_E D_{EE})/\operatorname{Pf}(C_E)$ is positive on every gauge field by accretivity and continuation from large mass. For $E=\varnothing$ take $F_E=1$. [Dirichlet and orientation proof](coordinate_decimation.md)

Give each site $y\in Q$ its own additive scalar mass shift $\delta_y$. Its sixth power uses all twelve coordinates there. The ordered top coefficient at a site is $\operatorname{Pf}(-C_y)/\operatorname{Pf}(C_y)=(-1)^6=1$. Exchanging whole sites preserves orientation. Thus, writing $Z_E=\int F_E\,d\mu_{\rm g}$,
$$
 [\prod_{y\in Q}\delta_y^6]Z(m+\delta)=Z_E,\qquad
 0< Z_E/Z_m\le c(m)^n\le(1+m)^{-n}.
 \tag{1}
$$
The first upper bound is the integrated local mass coefficient bound at full saturation. Here $c(m)$ is the spatial periodic scalar return resolvent of the canonical transfer at a site. Its comparison with the $4^3$ box gives
$$
 c(m)\le \frac1{64}
 \sum_{\substack{0\le j\le6\\\mathrm{binomial\ multiplicities}}}
 \binom6j(1+m+j)^{-1}.
 \tag{2}
$$
All uses of (1) concern the unmarked gauge integral of $F_E$. Gauge spectators enter after (1). [Mass coefficient theorem, (13)][mass] · [Spatial return bound and its $4^3$ comparison][scalar]

## Boundary hopping and pressure

Let $u$ vanish on $Q$ and set $H=(D_{EE}+D_{EE}^{\dagger})/2$. Its kinetic part $H-mI$ dominates $\lambda_h I$. Consequently $H\ge (H-mI)/2$. Every bond between $E$ and $Q$ contributes half its eliminated endpoint norm squared to the kinetic energy. Write $T=(4+m)I-D$ for the sum of the four directional Wilson hops. Each oriented bond transports one spin projection. The sum of the eight outgoing projection norms squared equals four times the site norm squared, as does the incoming sum. For $v,w$ on $Q$ let $a^2$ count the squared projected outgoing components of $v$ on $Q\to E$ bonds and $b^2$ the incoming components of $w$ on $E\to Q$ bonds. Cauchy–Schwarz on the internal directed bonds gives
$$
 |\langle w,T_{QQ}v\rangle|\le
 (4\|v\|^2-a^2)^{1/2}(4\|w\|^2-b^2)^{1/2}.
$$
Put $u=D_{EE}^{-1}T_{EQ}v$. Let $x^2$ count its outgoing projected components on $E\to Q$, and $y^2$ its incoming ones on $Q\to E$. At the eliminated endpoint of each crossing bond these are complementary spin projections. The unitary gauge and seam factors preserve their norms. Therefore
$$
 x^2+y^2=
 \sum_{\substack{(z,q)\ \mathrm{crossing\ bonds}\\z\in E,\ q\in Q}}
        \|u(z)\|^2
 \le4\langle u,Hu\rangle
 =4\operatorname{Re}\langle u,T_{EQ}v\rangle\le4ay.
 \tag{3}
$$
Completing the square gives $x\le2a$, hence $|\langle w,T_{QE}u\rangle|\le2ab$. The retained Schur matrix $S=D_{QQ}-D_{QE}D_{EE}^{-1}D_{EQ}$ now satisfies
$$
 \begin{aligned}
 |\langle w,((4+m)I-S)v\rangle|
 &\le (4\|v\|^2-a^2)^{1/2}(4\|w\|^2-b^2)^{1/2}+2ab\\
 &\le 8\|w\|\|v\|,\qquad \|S\|\le M=12+m .
 \end{aligned}
 \tag{4}
$$
The last inequality is Cauchy–Schwarz for the two terms after bounding the first by twice itself. This pays internal and boundary hops together for any $Q$. The one-Majorana shear gives the remaining quadratic $K=C_Q S$, with $C_Q$ unitary and $K$ skew. Its oriented vacuum Pfaffian has modulus at most $M^n$. Let $Z_{\rm abs}$ be the gauge integral of the absolute original oriented Pfaffian. Thus
$$
 c(m)^{-n}Z_E\le Z_m\le Z_{\rm abs}\le M^n Z_E,\qquad
 0\le\log(Z_{\rm abs}/Z_m)\le n\log(c(m)M).
 \tag{5}
$$
This compares the original signed pressure with the pressure of its own positive eliminated block. For $Q=R$ the exponent is $6N^4/h^4$. At $m=-3/(25\log N)$ the condition $18h^4\le25\log N$ suffices on the divisible cutoffs. The existing thermal sign estimate gives a stronger asymptotic vacuum sign cost on its negative-mass trajectory. Equation (5) also supplies the comparison with $Z_E$ needed for marked estimates. [Exact source shear][push] · [Single-Majorana orientation](partial_integration.md) · [Earlier thermal sign estimate][thermal]

## Total variation of the physical source coefficients

For an ordered subset $I$ of the $2n$ retained coordinates, let its coefficient measure be the original gauge measure marked by their ordered product, integrated over all fermions and divided by $Z_m$. For $|I|=2p$ its total variation equals
$$
 \frac1{Z_m}\int F_E\,|\operatorname{Pf} K_{I^c I^c}|\,d\mu_{\rm g}
 \le c(m)^n M^{n-p}.
 \tag{6}
$$
This includes arbitrary bounded measurable gauge spectators on the whole spacetime history, at the cost of their supremum norm. Odd marks integrate to zero. Repeated coordinates vanish. For individual fine coordinate words, choose $Q$ to contain all their sites. The full polynomial then retains every coincident contraction in the marked integral. The estimate is valid at a singular $S$.

The donor norm at radius one is the sum of the moduli of all blade coefficients. More generally multiply a coefficient of degree $2j$ in $\exp(-\lambda_Q^TK\lambda_Q/2)$ by $t^j$, $t>0$. In a unitary skew normal form let $\sigma_1,\ldots,\sigma_n$ be the singular values, once per pair. Unitary change of coordinates preserves the exterior Hilbert norm. Consequently
$$
 \sum_{\substack{|L|=2j\\\mathrm{coordinate\ subsets}}}|\operatorname{Pf}K_{LL}|^2
 =\sum_{\substack{|J|=j\\\mathrm{singular\ pairs}}}
       \prod_{i\in J}\sigma_i^2\le\binom nj M^{2j}.
$$
Cauchy–Schwarz first on a degree and then on the degree sum bounds the normalized integrated weighted norm by
$$
 c(m)^n\sum_{\substack{0\le j\le n\\\mathrm{pair\ degrees}}}
      \sqrt{\binom{2n}{2j}\binom nj}(Mt)^j
 \le\big[c(m)(1+(Mt)^{2/3})^{3/2}\big]^n .
 \tag{7}
$$
For the second inequality weight the first binomial by $u^{2j}$ and the second by $((Mt)/u)^{2j}$, then use $u=(Mt)^{2/3}$. Under any normalized positive gauge blocking kernel the integral of the coefficient norm cannot increase, by the triangle inequality and Fubini. This pushforward keeps the retained fermion coordinates fixed. In particular (7) at $t=1$ supplies the analogue of the donor's integrated norm. For $|m|\le1/2592$ it is less than $(9/2)^n$, using $c(m)<2/7$, $M<(229/100)^3$ and $(1+(229/100)^2)^3<(63/4)^2$. [Donor blade norm][banach]

A part of the physical source hierarchy has an estimate that **decreases** with retained volume. In (6), $2j=2n-|I|$ counts missing coordinates of the source. For $j\le\alpha n$ and $t=1/(8M)$, (7) gives for the sum of total variations over all such sources
$$
 \big[c(m)(8M)^\alpha(5/4)^{3/2}\big]^n .
 \tag{8}
$$
Every coefficient can be tested by its own unit-supremum gauge spectator. Take $\alpha=1/5$ for every $Q$. The right side decreases with $m$ at fixed $Q$: each summand in the upper bound (2), multiplied by $M^\alpha$, has logarithmic derivative $\alpha/M-1/(1+m+j)<0$. The same holds for the defining spatial resolvent since the kinetic denominator is at most $7+m$. Evaluate (2) at $m=-1/40$ to obtain $c(m)\le24576081257960/85950509453991$ there. Substitution in (8) gives the uniform bound
$$
 \sum_{\substack{|I|\ge 8n/5\\\mathrm{retained\ source\ subsets}}}
     \|\text{coefficient measure of } I\|_{\rm TV}
 \le(24/25)^{n/10}\qquad (R\subseteq Q).
 \tag{9}
$$
These estimates concern each fixed $Q$ and include every allowed placement and saturation on it. They control a sum of absolute measures before gauge integration. For sources of low degree (7) still has a retained-volume cost. The donor's localized `planetary` additionally assumes reflection compatibility (`Healing`), unit normalization, continuity, an even lattice side of at least four, room for the reflected patch, and its support condition (`Fence`). The Wilson physical averaged fermion block, signed Ward determinant and all-depth source estimate remain open. [Donor localized theorem][norm]

Independent internal AI reviews by OpenAI Codex: the scope reviewer checked the orientation, directed-bond estimate on arbitrary enlarged sets and the all-mass truncated degree estimate. The transfer reviewer checked the integrated coefficient norm, gauge spectators, and full smeared fine-row bound. [Fine linear rows and replay](coarse_volume_norm_review.md) · [Exact saturation and constants](check_retained_pressure.py)

[norm]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L15-L28
[banach]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Banach.lean#L14-L28
[push]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L52-L79
[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/intrinsic_covariance_20261125/local_mass_sources.md
[scalar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/october/connected_scalar_saturation.md
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_contractive_cofactors.md
