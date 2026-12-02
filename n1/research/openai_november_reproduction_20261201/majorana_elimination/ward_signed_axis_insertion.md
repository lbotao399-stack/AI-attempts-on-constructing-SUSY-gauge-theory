# A positive signed insertion supported on approximately reducible fields

Wilson–Majorana B08/C14, [Issue 107][issue], input [31798fe0][input]. Li Botao, human operator. OpenAI Codex, calculation. The [November QCD marker][qcd] and [chiral marked integral][chiral] retain the original density and vacuum. Here the mark is an explicit bounded function of the gauge links. All fermions, both temporal arcs and the physical partition are those of the original thermal theory.

Let $r$ be a chord radius on the unit colour sphere with probability area $dn$. The cap of this radius has area $a=r^2/4$ for $0<r\le2$. Write $h(n,n')$ for the area of intersection of the two caps divided by $a$. On the periodic gauge lattice put
$$
 H_r(U)=\int\prod_{\substack{e=(x,y)\\\mathrm{positive\ links}}}
       h(n_x,\operatorname{Ad}(U_e)n_y)\prod_{x\;\mathrm{sites}}dn_x .
$$
This function is gauge invariant, $0\le H_r\le1$, and $H_2=1$. On its positive set a site field of unit vectors exists with **every** link discrepancy at most $2r$. Write $Z_{m,h}$ and $Z_{{\rm g},h}$ for the integrals of this mark against the signed Wilson–Majorana weight and the pure Wilson weight, respectively. The original signed vacuum is $Z_m$.

## Signed comparison

At every finite cutoff and every $m>-1$,
$$
 Z_{m,h}\ge(1+m)^{6V} Z_{{\rm g},h}>0.                                \tag{1}
$$
The same mass comparison holds with any bounded nonnegative gauge-invariant spatial multiplication inserted identically at every time slice, with strict positivity when the resulting pure integral is positive.

Indeed, the cap kernel on $L^2(S^2,dn)$ is real symmetric and Hilbert–Schmidt. The integral operator of $h$ is its square divided by $a$, hence positive and trace class. It commutes with rotations. In temporal gauge tensor the physical gauge convolution with the product of these sphere operators, one per spatial site. A temporal link transports the two arguments by its adjoint rotation. Integrating the temporal holonomy projects onto the joint invariant subspace of the slice gauge, sphere and full Fock variables. Equivalently, composing the slice kernels around the time circle and inserting this projection transports the axes around the original seam. The axes are periodic; the Fock trace retains the antiperiodic gluino. All factors commute with the joint gauge action.

Multiply the spatial Wilson weight by the spatial factors $h$, and by the fixed spatial insertion when present. These are nonnegative multiplication operators independent of the mass. In the [canonical transfer proof][mass] the local Fock densities at $m<m'$ satisfy
$$
 \left(\frac{1+m}{1+m'}\right)^{6V_s} F_{m'}^{\rm can}
      \le F_m^{\rm can}\le F_{m'}^{\rm can},
$$
where $V_s=N^3$ is the spatial volume. Multiplication by the common spatial weight and congruence with the square root of the enlarged positive kinetic operator preserve this order. On the invariant subspace the min–max principle compares the eigenvalues individually. Raising those eigenvalues to the temporal period and summing recovers the original signed integral times the gauge mark by the kernel composition above. The leading coefficient of the oriented Pfaffian polynomial in $m'$ is one at every $U$. Dividing by $(1+m')^{6V}$ and taking $m'\to\infty$ proves (1), also when the kinetic operator or spatial multiplier has a kernel.

## Size of the marked expectation

Rotate each integrated $n_x$ to the third axis by site changes of the gauge variables. Haar, the Pfaffian and the Wilson weight are invariant. In the [quaternion link chart][tube], $h$ depends only on $|z|$ and is supported on $|z|\le r$. Its one-link Haar integral is $a$: averaging one cap centre makes the probability of containing each point equal to $a$. After division by this mass, each link has a rotationally symmetric transverse disk coordinate and an independent uniform circle phase. Let $Z_{U(1)}$ be the integral of the embedded torus Wilson action over all of those phases with Haar probability. The face estimate of the preceding proof gives $|E(U)-E(U|_{z=0})|\le72V r^2$. Consequently
$$
 e^{-72\beta V r^2}\le
 \frac{Z_{{\rm g},h}}{a^{4V} Z_{U(1)}}\le e^{72\beta V r^2}.           \tag{2}
$$
For $\beta=4\log N$, the triangular single-face upper bounds and the spanning-tree lower bounds [for both groups][tube] give $e^{-CV}\beta^{3V}\le Z_{U(1)}/Z_{\rm g}\le e^{CV}\beta^{3V}$. For the circle lower bound put each non-tree phase in $[-1/\sqrt\beta,1/\sqrt\beta]$. Thus, uniformly for $-1/2\le m\le1/2592$ and $r\le1/\sqrt\beta$,
$$
 e^{-CV} a^{4V}\beta^{3V}\le\frac{Z_{m,h}}{Z_m}
                         \le e^{CV} a^{4V}\beta^{3V}.                  \tag{3}
$$
This estimates the expectation of the specified observable under the original **signed** vacuum. It uses (1) in the numerator, the same unmarked mass floor in the denominator, and $|p_m|\le(8+m)^{6V}$.

## The sharp tube bound through zero bare mass

Let $J(U)$ require the fundamental half-trace of the spatial $(1,2)$ plaquette at spatial origin to have absolute value at most $7/8$ on every time slice. It is a product of identical spatial indicators, so (1) applies with this insertion. On $J$ the adjoint rotation of the designated plaquette at time zero has angle $2\alpha$ with $|\sin\alpha|\ge\sqrt{15}/8$. Whenever the four overlap factors are positive, transporting the root vector around their plaquette gives a discrepancy at most $8r$. For the rotation axis $u$ the discrepancy squared is $4\sin^2\alpha[1-(u\cdot n)^2]$. Hence the admissible root axes occupy area at most $16r^2/\sin^2\alpha$: the scalar $u\cdot n$ is uniform on $[-1,1]$. Keep this restriction and bound all non-tree overlap factors by one. Integration of the leaves of a spanning tree costs exactly $a$ per edge. This proves
$$
 0\le JH_r\le C a^V\,\mathbf1_{\{\text{some oriented axis field has maximum error }\le2r\}}.
                                                                         \tag{4}
$$

The pure marked mass with $J$ has the lower bound
$$
 Z_{{\rm g},h,J}\ge e^{-CV}a^{4V}\beta^{-(3V+1)/2},
 \qquad 0<r\le\beta^{-1/2}.
$$
To see this, in the common-axis frame put each $|z|\le r/64$. The two cap centres are at distance at most $r/32$, so a cap of radius $r/2$ lies in their intersection and $h\ge1/4$. Gauge-fix the remaining circle phases on a spanning tree. Their rotations preserve $|z|$. Each of the $N$ designated spatial plaquettes has a non-tree edge; pick one on each slice. Allow its phase in $\pi/4\pm1/(64\sqrt\beta)$ and all other non-tree phases in $0\pm1/(64\sqrt\beta)$. Each designated face has base angle within $1/(16\sqrt\beta)$ of $\pm\pi/4$ and the full half-trace error is at most $12r^2/64^2$. This gives $J=1$ for $N\ge36$. The at most $6N$ faces touching special edges cost at most $12\beta N$, and the other faces cost at most $CV$ altogether in the exponent. Since $\beta N\le CV$ the lower bound follows.

Combining (1), (4) and the pure $SU(2)$ upper bound of [the preceding theorem][tube] gives, for every mass in the entire interval above, including zero,
$$
 \frac{\int_{\{\mathrm{maximum\ error}\le2r\}}\max(p_m,0)e^{-\beta E}\,dU}{Z_m}
 \ge \frac{Z_{m,h,J}}{Ca^V Z_m}\ge e^{-CV}(r\sqrt\beta)^{6V}.        \tag{5}
$$
The middle term is strictly positive in the full signed law. The upper bound for the larger root-mean-square line tube was proved in [the same source][tube]. Taking $r=\rho/2$ gives the matching exponent $6V$ for either tube uniformly through $m=0$. For $m>0$ accretivity and mass continuation give $p_m>0$, and continuity gives $p_0\ge0$. Thus (5) bounds the unweighted signed tube integral itself at all these nonnegative masses. At negative mass (4) compares nonnegative measures only after taking the positive part; the signed result there is the specified insertion in (3) or (5).

## Recovery of the embedded source at fixed cutoff

Let $f(U)$ be the **entire** Wilson-weighted vacuum polynomial or Wilson-weighted undivided gauge-invariant Ward row (the Wilson exponential is included). At fixed $N,\beta,m$ integrate $f H_r$ against product Haar. Write $L_{ej}$ for the source's link derivative generated on the left by $-i\sigma_j/2$ in the Pauli basis. With $D$ the full set of diagonal links, Haar circle phases give
$$
 \frac{1}{a^{4V}}\int f H_r\,dU
 =\int_{D}\left[f+a\sum_{\substack{e,j\\\mathrm{links,\ three\ generators}}}L_{ej}^2 f\right]d\theta
       +O_{N,\beta,m,f}(r^4).                                          \tag{6}
$$
The angular operation in (6) is independent of the physical current normalization. To compute its coefficient, sample the new axis from the original cap followed by another cap of the same radius about that intermediate point. This has density $h/a$. Each cap step sends the mean axis to $(1-a)$ times the initial axis by the uniform cosine law. Since $2|z|^2=1-n\cdot n'$, one has
$$
 \mathbb E |z|^2=a-a^2/2.
$$
At fixed phase a link equals a transverse left rotation of the diagonal link with fundamental angle $s=\arcsin|z|$ and uniform azimuth. Its Taylor expansion through cubic order uses the generator $2s(\cos\phi\,L_{e1}+\sin\phi\,L_{e2})$. Odd terms average to zero. The quadratic term averages to $\mathbb E s^2(L_{e1}^2+L_{e2}^2)$, with $\mathbb E s^2=a+O(r^4)$. Different links have independent azimuths. At fixed cutoff the fourth derivatives are bounded on the compact group, so the integrated remainder is $O_{N,\beta,m,f}(r^4)$. The remaining $L_{e3}^2$ integrates to zero by Haar periodicity of that link phase. This proves (6) also for singular Wilson configurations, since the undivided rows are cofactor polynomials.

At $r=2$ the mark is the identity. As $r\downarrow0$ at fixed cutoff, the leading coefficient in (6) is the exact compact $U(1)$ gauge integral of the original embedded source. From (1) its signed vacuum is at least $(1+m)^{6V} Z_{U(1)}$. Dividing each row by that same vacuum and taking the two independent products preserves the original Ward prescription at each radius. The sign of its unrestricted numerator at the interacting endpoint is still open.

[Exact checks](check_ward_signed_axis_insertion.py) verify the sphere cap moments, the Cartan Laplacian coefficient and the powers in (3)–(5). Distinct internal OpenAI Codex reviewer `scope_review` checked the enlarged transfer, supplied the pinned spatial plaquette for (5), and checked the fixed-cutoff limit for complete polynomial sources.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/31798fe06c27612d50e46a6bed0aa7e2b337012aac
[tube]: ward_reducible_gauge_volume.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L165-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/inputs/wilson_mass_normalization.md
