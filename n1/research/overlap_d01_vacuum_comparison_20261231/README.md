# A vacuum comparison for the original neighbouring pair

[Lean entry](SeaRatio/Result.lean) · [Ordered Pfaffian](SeaRatio/Vacuum.lean) · [Trace bound](SeaRatio/Envelope.lean) · [Decision theorem](SeaRatio/Risk.lean) · [Verification](REPLAY.md)

On the original four-antiperiodic lattice, an upper bound on the **empty** partition function ratio at one mass controls the response of the prescribed adjacent bare pair at **every smaller mass**, including zero. The constant is independent of the lattice size, gauge coupling, spectral window and decision rule. For this pair, exact recovery of the sign at any one positive mass implies exact recovery at zero using the very same predictor.

## What is controlled

Keep the regulator, orientation, density, link, spin and colour conventions of the [zero-mass construction](../overlap_d01_fixed_zero_20261231/README.md) and the [positive-mass law](../overlap_d01_spectral_response_20261231/README.md). Write $N=12n^4$, with $n\ge2$ even. At dimensionless mass $m\in[0,1]$ use $D_m=mI+(1-m)D$ and the original ordered Pfaffian $p_m(U)$. Let $g$ be the gauge density and $Z_m=\int g p_m$ the original positive denominator. The input parameter of §1 of [Positive](../overlap_adjoint_20261205/SharpResonance/positive.md) is a mass in this convention. The field named `rho` in the Lean stage stores **mass divided by spacing**.

Fix a site $x$, an axis $\mu$ and a spin row $l$. Use the unique nonzero column $j$ of row $l$ of $\gamma_\mu$ and let $\lambda$ include the seam sign. The ordered rows are $e_{x+\hat\mu,j,b}$ and $\mathcal C\overline{e_{x,l,a}}$, with the original overlap dressing and whole singular-height projections on the first row. Write $V_m(\phi)$ for the resulting normalized bare reading against a measurable complex test of the observed link $u$ and height $c$, with $|\phi|\le1$. Write $\nu_m$ for the positive height measure of the transported row and $R_{ab}$ for the real adjoint entry. Probability Haar is denoted by $du$. The two earlier constructions give

$$
-\lambda V_m(\phi)=\int \phi(u,c)\,\sigma(u)\,d\mu_m(u,c),\qquad
d\mu_m=|R_{ab}(u)|\,du\,d\nu_m(c),\qquad
\sigma(u)=\operatorname{sign}R_{ab}(u)
$$

with the same fixed tie convention at zero. In particular $\mu_m$ has half the mass of $\nu_m$. Neither measure is rescaled to be a probability.

For $0\le s\le t\le1$, put

$$
K=\frac{\sqrt{13}-3}{4}<0.152,\qquad
\delta=1-\frac{Z_s}{Z_t}\in[0,1).
$$

The [main comparison](SeaRatio/Limit.lean) for every Borel set $E$ is

$$
0\le Z_t\nu_t(E)-Z_s\nu_s(E)\le K(Z_t-Z_s),
\qquad 0\le\nu_s(\mathbb R)\le K.
\tag{1}
$$

Consequently $\nu_t=(1-\delta)\nu_s+\eta$, where $\eta$ is positive and $\eta(\mathbb R)\le K\delta$. Thus the two sides of the normalized comparison keep the actual starting value $p=\nu_s(E)$,

$$
-\delta p\le \nu_t(E)-p\le\delta(K-p).
\tag{2}
$$

The [same decomposition](SeaRatio/Colour.lean) holds for $\mu_t,\mu_s$ with $K/2$. It gives a bound $K\delta/2$ on every joint event and $K\delta$ on every complex disk test. At $s=0$ this last bound applies [directly to the original word](SeaRatio/Edge.lean) and to the change in its maximal visible magnitude under any sub-sigma-algebra of the joint record. It holds simultaneously in the site, spin, colours, axis and report. One may choose different reports at different cutoffs, comparing the same report at the two masses for each cutoff.

## Why the Pfaffian pays the spectral cost

On $g(U)\ne0$ let $t_j$ be the eigenvalues of $D^*D$, counting complex dimensions. They lie in $[0,1]$. The [Pfaffian square theorem](../mass_gap_u04_actual_ward_gram_20261230/WardGramPfaffian.lean) uses the same slot ordering. Unitarity of the charge matrix, reality of the vacuum and the overlap circle identity give

$$
p_m^4=\det(D_m^*D_m)=\prod_j [t_j+(1-t_j)m^2].
\tag{3}
$$

The [polynomial identity](SeaRatio/Determinant.lean) follows by equality on an infinite sequence of positive masses. For each interior value $u\in(0,1)$ the factor $u+(1-u)X^2$ has two simple complex roots, shared by no other value. Root multiplicity on the left of (3) is divisible by four. Thus the number of slots with $t_j=u$ is [divisible by four](SeaRatio/Quartet.lean). This argument uses no continuous choice of eigenvectors or frames. The factor at $u=0$ has a double root, so the argument for interior values would not justify the same conclusion at zero.

For $c^2=u$ in the interior spectrum put $k_m(c)=c^2+(1-c^2)m^2$. Remove four equal factors in (3) and compare all remaining factors at $s,t$. Positivity of the oriented massive Pfaffian gives $p_s\le p_t$ and $p_s k_t(c)\le p_t k_s(c)$ at positive masses. The [proof](SeaRatio/Compare.lean) uses cross multiplication.

For the Wilson matrix $X$ put $A=|H|$ for the modulus of the Hermitian Wilson operator. If $E_c$ is the entire height projector, let $h_c=\Re\operatorname{Tr}(AE_c)$. At positive masses the [resolved density](../overlap_d01_spectral_response_20261231/SeaFilter/Coefficient.lean) for this pair is

$$
r_m(c)=\frac{4c^2(1-c^2)h_c}{k_m(c)},\qquad
Z_m\nu_m(E)=\frac1{8N}\int g p_m\sum_{c\in E}r_m(c).
$$

Each distinct height is summed once. At $c=0,1$ the positive-mass response vanishes. At interior heights $r_t\le r_s$, while the four-factor cancellation gives $p_s r_s\le p_t r_t$. Subtracting in that order gives

$$
0\le p_t r_t(c)-p_s r_s(c)
\le (p_t-p_s)\,4(1-c^2)h_c .
\tag{4}
$$

## The volume factor cancels

Write $X=3I+\sum_\mu B_\mu$. Each $B_\mu$ is unitary by the single-direction Wilson identity. Its matrix elements are supported on the two neighbours in direction $\mu$. Directions have disjoint support and miss the diagonal. At side two the forward and backward sites coincide within each direction. They are kept together in $B_\mu$. Hence [every column](SeaRatio/Wilson.lean) has squared norm $13$ and $\Re\operatorname{Tr}X=3N$.

The polar factor $V=2D-I$ satisfies $VA=X$ and $V^*V=I$ on the gauge support. Thus $\operatorname{Tr}A^2=13N$ and $\operatorname{Tr}A\le\sqrt{13}N$. Summing the envelope of (4) even over the kernel gives

$$
\begin{aligned}
\sum_c4(1-c^2)h_c
&=\Re\operatorname{Tr}\big(A(2I-V-V^*)\big)\\
&=2\Re\operatorname{Tr}(A-X)\le 8NK.
\end{aligned}
$$

The gauge density is nonnegative. Outside its support both integrands vanish. [Integrating (4)](SeaRatio/Sandwich.lean) with one and the same gauge measure proves (1) for positive masses. Send the lower mass to zero on the original grid, using continuity of the denominator and [convergence on every Borel set](../overlap_d01_fixed_zero_20261231/SeaZero/Heights.lean) for the undivided word. No inverse is evaluated on a zero mode.

## Decisions and the physical window

Let a binary predictor $q$ be measurable for the chosen report. Write $L_m(q)=\mu_m\{q\ne\sigma\}$, and $B_m$ for the attained minimum. At $s=0$ the positive excess measure gives

$$
0\le L_t(q)-(1-\delta)L_0(q)\le K\delta/2.
$$

This also holds for $B_t,B_0$ by testing each optimizer at the other mass. If $L_t(q)=0$ then $L_0(q)=0$ [exactly](SeaRatio/Mistake.lean), since $1-\delta>0$. For a positive-mass optimizer $q_t$ the difference of the two increments gives

$$
L_0(q_t)-B_0\le \frac K2\left(\frac{Z_t}{Z_0}-1\right).
$$

The [final theorem](SeaRatio/Result.lean) uses just $Z_b\le (1+e) Z_0$ at one mass $0<t\le b\le1$. The same bound then holds with $Ke/2$ on the right, and the signed reading changes by at most $Ke/(1+e)$. For the physical application take $b=a_N^2\exp(-\sqrt{x_N})$. Under the hypotheses of [Positive §1 (1)](../overlap_adjoint_20261205/SharpResonance/positive.md) one may take

$$
e_N=C(1+N)^C\big(\exp(-2\sqrt{x_N})+a_N^{1-10^{-9}}\big)
$$

where $N$ in this last formula is the source's scale index. The use of the written estimate for $e_N$ is conditional. The finite comparison and the implication from a supplied ratio are formal. The larger mass $a_N/\beta_N$ would need an independent comparison. The [existing scope restriction](../overlap_adjoint_20261205/SharpResonance/ROOT_SCOPE_HOLD.md) on the whole independent-height problem is unchanged. The argument is specific to the prescribed adjacent pair and its height and link reports. Other ordered words, the full retained output and uniform physical input for the interacting theory remain separate.

## Provenance

Adjoint overlap [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Main input `ad1fa1d2fef8e1e3b09eb80f4c2c5f70e718ecaa`. The [zero-mass package](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2154) entered unchanged through [#2157](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2157). Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the mathematics, Lean and verification.
