# Signed terminal deletion and the fitted October factors

Human operator Li Botao. Independent OpenAI Codex AI scope review, 26 November 2026.

At thermal fine side $N$ take the Wilson curvature window $m\ge-g$, $g=c_*/[2(1+\beta)]$, and $4\log N=K\beta$ with fixed $K>0$. Integrate every coarse gauge field, set the final fermion to zero, and keep all original fine sources. The determinant of the terminal covariance belongs to the measure throughout.

### The ratio-three statements

For the actual chain of sampled real, spin-trivial averages the charge-normalized Gaussian has covariance $c_{3L}=(I+Q_{j+1}c_LQ_{j+1}^{\dagger})/3$ with $c_1=0$. Thus $I/3\le c_L\le I/2$ after the first step. Its zero-terminal-field weight on the original fermion has scalar $d=\det(c_L)^{1/2}$ and positive penalty $H=L^{-1}Q_L^\dagger c_L^{-1}Q_L$. The composition follows by integrating the full retained linear source at fixed history. On the bare good event the accretive inverse gives $|\det(I+H^{1/2}D_W(m)^{-1}H^{1/2})|\ge1$. Continuity along $tH$, $0\le t\le1$, fixes the oriented Pfaffian sign. [Gaussian transform, (5)–(8)][composition]

In the [late comparison][late] let $P$ and $P_L$ be the signed bare and clamped Pfaffians, $d\nu$ the common Wilson/Markov weight including $d$, and $Z,Z_L$ the respective signed integrals. With $r=6(N/L)^4$ and $\varepsilon'$ the paper's bare exceptional fraction bound, put $\delta=[(1+3/(Lg))^r-1]/(1-\varepsilon')$. The nonempty terminal-pair expansion and the good-field sign give
$$
\int |P_L-P|\,d\nu\le\delta\int |P|\,d\nu,\qquad
Z_L\ge(1-2\varepsilon'-\delta)\int |P|\,d\nu .
$$
The norm of a signed measure is the integral of its absolute density. Consequently
$$
\left\|\frac{P_Ld\nu}{Z_L}-\frac{P d\nu}{Z}\right\|
\le\frac{\delta[1+(1-2\varepsilon')^{-1}]}{1-2\varepsilon'-\delta}.
$$
This tends to zero for $(N/L)^4=o(\beta^2)$. It controls every bounded test of the full history against the contact-weighted signed reference.

For [local deletion][local] use independent uniform selectors at the sites and bonds of each level. A site's single chosen frame is shared by all incident bonds. Given the endpoint frames, use the connector and bond selector to choose the prediction. Independent left noise then has exactly the density prescribed for the outgoing link. Stiffness can depend on the chosen scale. Fixing this input randomness leaves a function of the private fine links with a geometric domain of dependence. Disjoint centered children imply site-diagonal $c_L$, including each entire color block. Removing all terminal sites in this domain therefore leaves both the remaining determinant and the remaining penalty matrix fixed when the tested links vary. [Original transition][step] [Patch construction][patch]

Each private fine link then occurs only in the bare hopping entries. The [degree-24 rectangle inequality][bare] applies to every complementary Pfaffian tensor after this deletion, including singular configurations. Inserting and removing the deleted charge pairs costs the same factors by the alternating multilinear expansion. No derivative of the measurable choices enters. With $B=\lfloor\sqrt{1+\beta}\rfloor$ and six pairs per affected terminal site, the two binomial sums convolve to the factor $(1+3/(Lg))^{2r_B}$. The determinant ratio contributes $(3/2)^{r_B}$. The maximizing source-order argument then gives negative fraction at most $\lambda/(1-\lambda)$ and integrated source comass at most $g^{-q}/(1-3\lambda)$ after division by the same signed vacuum. This verifies both estimates for the stated bounded-radius ratio-three sequence.

### Variable odd factors on the fitted geometry

The [October calendar][calendar] has $J\ge4$, $J(m+1)\le J(m)+1$, nondecreasing $J$ and nondecreasing factors as the index increases towards the fine lattice. Its logarithmic cost and the strict positivity of the stage parameters imply
$$
\log\ell>J(m+1)^2\log2
$$
for the step from level $m+1$ to $m$ of factor $\ell$. In particular $\ell>2^{16}$ on such a calendar. Ratio three in the preceding arguments is a kernel specialization. The fitted factors themselves admit the following extension.

Use the [normalized odd-ratio fermion kernel (2)][odd] at each step. Write $L$ for the product of the original blocking factors and $\ell$ for the last factor. Its covariance, scalar and fine penalty are
$$
c=\ell^{-1}(I+Q c_{\rm prev}Q^\dagger),\qquad
d=\det(c)^{1/2},\qquad H=L^{-1}Q_L^\dagger c^{-1}Q_L .
$$
All factors are at least three. Induction gives $c\le I/2$ at each step and hence $c\le3I/(2\ell)$. If there are at least two steps, the previous factor $\ell_{\rm prev}$ is at least $\ell$. Therefore
$$
\frac{I}{\ell}\le c\le\frac{1+3/(2\ell_{\rm prev})}{\ell}I,
\qquad \frac{\|c^{-1/2}Q_L\|^2}{L}\le\frac{\ell}{L}\le\frac1\ell .
$$
The first inequality controls the determinant ratio per deleted pair, and the second controls each pair insertion.

The input radius of a step of factor $\ell_i$ and order $J_i$ is at most $C\ell_i(J_i+3)$ in that step's input units. This includes both endpoint patches, the connector, the own-cell transport and rounding to whole cells. If the input differences lie in a box of side $b_i$, the next box has side at most $b_i/\ell_i+C(J_i+3)$. With $j$ steps and $J_j$ the last order, $J_{j-h}\le J_j+h$. The geometric sums of $3^{-h}$ and $h3^{-h}$ are finite. Thus the terminal box and number $r_B$ of its charge pairs satisfy
$$
b_j\le C(B/L+1+J_j),\qquad
r_B\le C[(1+J_j)^4+B^4/L^4].
$$
This recursion simultaneously encloses changed gauge links, averaged rows and contact blocks. For the first step alone only the rows of $Q$ on directly intersected centered cells can change and its covariance is $I/\ell$. One then has $r_B\le C(1+B/L)^4$ independently of $J$.

For $j\ge2$ the local deletion argument now costs at most
$$
\lambda \le N^4 4^{-B^4/81}
\left[(1+3/(2\ell))
       (1+\ell/(Lg))^2\right]^{\max r_B}.
$$
Set $t=2+\beta$. For $3\le\ell\le t^2$, the product of $1+(\log\ell)^2$ with the logarithm in square brackets is bounded by $C\log^3 t$. For $\ell>t^2$ the same product is bounded by $Ct(1+\log^2\ell)/\ell\le C(1+4\log^2 t)/t$ for all sufficiently large $t$, by monotonicity of $(1+\log^2 s)/s$. The calendar inequality bounds $(1+J_j)^4$ by $C[1+(\log\ell)^2]$. It follows at every depth that
$$
\log\lambda\le K\beta-\frac{\log4}{81}B^4
   + C\log^3 t + C B^4 \frac{\log t}{L^4}.
$$
At $j=1$ the same inequality follows from the sharper row count, the constant determinant and $\ell/L=1$. For a sufficiently large fixed constant in $L^4\ge C_0\log(2+\beta)$, this gives $\lambda\le e^{-c\beta^2}$ uniformly over these factors and depths. The preceding signed-vacuum and all-source bounds consequently apply on the fitted geometry, conditional on the measurable October transitions and the stated bare mass window. The argument concerns the Wilson–Majorana extension with the indicated original bare source. It does not construct the calendar, tune the interacting critical mass, or bound a Ward ratio at that mass.

For the late total-variation comparison with at least two fitted steps, replace $3/L$ by $\ell/L$. Since $\ell^2\le L$,
$$
\frac{6(N/L)^4\ell}{Lg}\le C(1+\beta)\frac{[(N/L)^4]^{9/8}}{\sqrt N}\longrightarrow0
\qquad\text{if }(N/L)^4=o(\beta^2).
$$
The determinant-ratio bound $3/2$ per pair still suffices for $\varepsilon'$. This yields the same total-variation conclusion. At a single variable-ratio step the penalty coefficient is $\ell/L=1$ and the small-update argument has no such implication.

### The finite bare shooting and all-prefix estimate

In the [funded estimate][funded] let $n$ denote the cutoff index, $P$ the fixed physical period, $s_n$ the logarithmic inverse spacing and $N$ the fine side in sites. The actual finite-cutoff coupling $\beta_{n,p,n}$ occurs in the bare density by the starting condition for the represented history. With $\sigma>0$ the submitted slope and $\bar\beta$ its common bottom coupling, the finite one-step inequalities telescope to
$$
\log N=\log P+s_n,\qquad
\bar\beta+\tfrac34\sigma s_n
\le\beta_{n,p,n}\le
\bar\beta+\tfrac54\sigma s_n .
$$
For the fundamental $SU(2)$ price $1-\operatorname{Re}\operatorname{tr}_{\mathbf 2}(U)/2$, the present coefficient equals $\beta_{n,p,n}$ exactly. The [fixed-period running calculation][running] yields $\lim_{n\to\infty}\beta_{n,p,n}/\log N=11/(3\pi^2)$. The calculation uses the finite diagonal $m=n$. The calendar logarithmic cost uses $\mathrm{columns}\ge1$, a real stage parameter. [Scale and side][scale] [Funded finite shooting][shoot]

For $0<\epsilon\le1$ choose $h^2=\eta^2(1+\beta)^{-1-\epsilon}$. The conditional two-plaquette inequality gives, with the same degree-$24$ bound after deletion,
$$
\Pr(s_x\le h\mid\text{private-link exterior})
\le C(1+\beta)h^2\le 64^{-1}(1+\beta)^{-\epsilon}.
$$
The tower property over disjoint private pairs bounds the event that at least half of $M$ tests fail by
$$
2^M[64^{-1}(1+\beta)^{-\epsilon}]^{M/2}
=4^{-M}(1+\beta)^{-\epsilon M/2}.
$$
Taking $B=\lfloor(1+\beta)^{(1+\epsilon)/2}\rfloor$ strengthens the stated tail. This side fits inside $N$ at every sufficiently high cutoff, since $\beta=O(\log N)$. The rectangle gradient coefficient is at most $(2592\eta^{-2}+650)(1+\beta)^{1+\epsilon}$ as before. The positive cone cost is bounded by $C\log^3(2+\beta)+C B^4\log(2+\beta)/L^4$, while the negative rectangle logarithm is at most $-B^4[\log4+(\epsilon/2)\log(1+\beta)]/81$. The smallest product $L$ over nonempty prefixes is the first factor. It tends to infinity by the source's deep-stage condition and $J^2\log 2\le\log\ell$. Thus all prefixes satisfy the required absorption threshold $L^4\ge C_\epsilon$ simultaneously. For $g=[2(2592\eta^{-2}+650)]^{-1}(1+\beta)^{-1-\epsilon}$ this gives
$$
\lambda\le\exp[-c_\epsilon\beta^{2+2\epsilon}\log(2+\beta)],\qquad
\Pr_{\rm abs}(P_L<0)\le\frac{\lambda}{1-\lambda},\qquad
\frac{I_q}{Z_L}\le\frac{g^{-q}}{1-3\lambda}.
$$
The same phase-space estimate with $B=\lfloor\sqrt{1+\beta}\rfloor$ gives $\beta^2\log(2+\beta)$ in the exponent. The endpoint $\epsilon=0$ keeps the sufficient condition $L^4\ge C\log(2+\beta)$ from the previous section.

There is also a cutoff-dependent mass window uniform over all prefixes. Write $a$ for the first blocking factor at that cutoff and take $\epsilon=A/a^4$ for sufficiently large fixed $A$. Eventually $0<\epsilon\le1$. Since $L\ge a$, half of the negative $(\epsilon/2)B^4\log(1+\beta)/81$ term absorbs the positive $C(B/L)^4\log(2+\beta)$ cost. The remaining $-(\log4)B^4/81$ absorbs the terms of orders $\beta$ and $\log^3(2+\beta)$. This proves the same sign and source bounds with error $e^{-c\beta^2}$ uniformly over all prefixes for $g=c_0(1+\beta)^{-1-A/a^4}$. For the first prefix alone the full $c_0/(1+\beta)$ window follows at all factors from its [private-link degree of at most 48][first]. Only twelve odd charge coordinates in one centered cell and twelve bare hopping terms can depend on that private link.

### Negative-mass Hermitian square

For the [two-block Hermitian edge][edge], put $g=3m/(1+m)$ for $-1/2592\le m\le0$. In this paragraph $g$ is the edge energy. Expanding the displayed square gives the original cross term $-2\sqrt3\operatorname{Re}\langle Q_1x,y\rangle$ and $3/(1+m)=3-g$. The leftover term is $m(\|x\|^2-\|Q_1x\|^2)$. Its lower bound is $54mW$ from the cell variance, so the half-gradient keeps coefficient $1+54m\ge47/48$. The charged periodic trial $x=\sqrt3 Q_1^\dagger y/(1+m)$ makes each first-line term zero, and obeys the exact first Schur row. The cutoff and Schur correction may therefore use the nonnegative shifted form. This calculation verifies the stated Hermitian shift.

For the shifted singular-value section, the centered difference in direction $\mu$ on its three-site period maps $v_\mu$ to $1-3v_\mu^2/2$ and maps that polynomial to $-3v_\mu/4$. The original periodic Wilson scalar on this span is $3/2$. The cell equation thus has the exact solution
$$
C_\mu(v)=-m\,
\frac{(3/2+m)v_\mu\xi-(1-3v_\mu^2/2)\gamma_\mu\xi}{m^2+3m+3}.
$$
Both terms have mean zero. The two centered averaging factors give weight $1/81$ per endpoint, so the mean displacement from starting offset $v$ is $-v$. The cell equation cancels the resulting $+mh v_\mu\xi\nabla_\mu\phi$ defect in each direction. The two corrected Schur rows have norm bounded by $Ch^2\|y\|$, since the transported mixed covariant derivatives are bounded in the interior and the collar amplitudes are at most $Ch^3$ for $x_0$, $Ch^{7/2}$ for its correction. The intermediate field uses only $x_0$, preserving the single charged spin line required for cellwise cancellation. The same disjoint-halo lower-count proof and shifted Hermitian upper count therefore apply to singular values of $L_2(m)-gI$.

[composition]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md
[odd]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md
[step]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L72
[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L50-L154
[calendar]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L42-L118
[scale]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Scale.lean#L64-L122
[shoot]: ../../october/funded_wilson_endpoints.md
[running]: ../../october/selected_lattice_curvature.md
[funded]: funded_october_clamped_sources.md
[first]: first_funded_odd_ratio_sign.md
[late]: late_october_signed_history.md
[local]: october_local_terminal_deletion.md
[bare]: ../ward_ensemble/bare_wilson_plaquette_gap.md
[edge]: negative_mass_hermitian_lifshitz_edge.md
