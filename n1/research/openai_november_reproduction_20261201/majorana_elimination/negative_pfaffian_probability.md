# An explicit probability bound for both signs of the physical Pfaffian

Wilson–Majorana B08, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Li Botao, human operator. OpenAI Codex, calculation. Use the original thermal vacuum, all fundamental links and the [two-layer construction at 3d1c398](negative_mass_zero_pair.md). Let $V=N^4$, $3\mid N$, $N\ge36$, $m=-d$ and $0<d\le1/5$. Below $p$ denotes the oriented Majorana Pfaffian and $\Pr_{\rm abs}$ the normalized probability proportional to $|p|\exp(-\beta S_W/4)$ times product Haar. The [November norm test][donor] requires an integral on the actual measure. Here both sign sectors have an explicit cutoff-dependent lower weight on that measure.

For this vacuum calculation take the least positive antiperiodic momentum $\phi=(2j+1)\pi/N$ satisfying $\phi\ge5\sqrt d$. Then $\phi<5\sqrt d+2\pi/N<\pi$. Put
$$
 r=\frac{d^2}{2^{30}N^8},\qquad g=\frac{r^3}{1024N},\qquad \rho=\frac{g}{32}.
$$
On each sign at every $\beta\ge0$,
$$
 \Pr_{\rm abs}(\pm p>0)\ \ge \left(\frac{g}{18}\right)^{6V}
 \left(\frac{\rho^3}{16}\right)^{4V}
 \exp\!\left[-\beta V\left(\frac{d^2}{2}
       +2d\sin^2(\phi/2)+96\sqrt r+24\rho\right)\right].                 \tag{1}
$$
In particular at $\beta=4\log N$ and either $d=1/2592$ or $d=3/(25\log N)$ there is a constant $C$ independent of the cutoff with $\Pr_{\rm abs}(\pm p>0)\ge\exp[-C N^4\log N]$. At $N=36$, $d=1/2592$, replacing the action density in (1) by one and rounding the powers of two outwards gives $\Pr_{\rm abs}(p<0)>2^{-9204295680}$. The stronger large-volume estimate below uses a different field with quantized adjoint flux. The size of the negative fraction at simulation precision remains undetermined.

## Gap outside the two charged time sectors

Use homogeneous adjoint links as in the crossing proof with $1-\cos\theta=d$. Exclude the two reducing, spatially constant charged spin sectors, retaining all time modes in each excluded sector. The least singular value on their orthogonal complement is at least
$$
 G=\min\{N^{-4},d/(1024N^2)\}.                                      \tag{2}
$$
For nonzero transverse momentum $w=2-\cos p_1-\cos p_2\ge8/N^2$ use the two color blocks in that proof. With $a=1-d$, $h=\min_\pm(1-\cos(p_0\pm\phi))$ and $h_0=1-\cos p_0$, their lower diagonal bounds are $aw+h,d+aw+h_0$. The comparison matrix with off-diagonal entry $-2\sqrt{dw}$ has determinant at least $a^2w^2$ because $h+h_0\ge4\sin^2(\phi/4)\ge2\phi^2/\pi^2\ge50d/\pi^2>4d/a$. The middle inequality is the sine chord on $[0,\pi/4]$. Its trace is at most 16, so the Hermitian part is at least $a^2w^2/16>N^{-4}$. At $w=0$ a nonzero third momentum contributes at least $8/N^2$. When the third momentum vanishes and $p_0\ne\pm\phi$, both charged temporal shifts have distance at least $2\pi/N$ from resonance and $1-\cos p_0\ge2/N^2$. These lower bounds for the Hermitian part bound the singular value.

At either resonance and $w=p_3=0$, take a unit vector in the complement. Its resonant-color part now has the opposite spin from the excluded kernel. Write $v$ for this part and $v'$ for the remaining colors. Their Hermitian part is block diagonal here and the latter block is at least $2/N^2$. If the norm of $D_W(v+v')$ were below $d/(1024N^2)$ then $\|v'\|\le\sqrt d/32$ and $\|v\|>1/2$. The forward and backward spatial differences map $v$ into color $e_z$ with norm $\sqrt2\sin\theta\|v\|$, from $(\pm i\gamma_1-\gamma_2)/\sqrt2$ on the opposite spin. Hence
$$
 \sqrt2\sin\theta\|v\|\le d/(1024N^2)+9\|v'\|<\sqrt d/2 ,
$$
contrary to $\sin^2\theta=d(2-d)\ge d$. This proves (2).

## Two explicit fields of opposite Pfaffian sign

Take $1-\cos\eta=r$, $\eta>0$, for the two pulses on spatial direction 3. At fixed $m$ vary $u=1+m+1-\cos\theta$ between $1-4r/N$ and 1. The baseline value of $\theta$ changes by at most $8r/(N\sqrt d)$, by $1-\cos\theta\ge d/2$ on the interpolation. The two directed Wilson spin projections cost at most the largest adjoint link change per direction. Thus the operator changes by at most $16r/(N\sqrt d)+2\sqrt r\le4\sqrt r<G/2$. The same reducing subspaces work throughout, and their complement keeps a singular floor $G/2$.

Use the exact period matrix $M$ of the crossing proof on the charged time subspace. Set $b=u+r=1+kr$ and $s=2r-r^2=\sin^2\eta$; at the two endpoints $k=1-4/N$ and $k=1$. Direct multiplication gives
$$
 Y=b^2+s+s(1-b^{-2})+s^2/b^2,quad
 q=\sqrt s\,(b^2+s-1)/b^2,quad z=u^{N-2},\quad
 \det(I-M)=\frac{q^2-(Yz-1)^2}{Yz}.
$$
For both endpoints $1\le b\le1+r$, $0\le1-b^{-2}\le2r$ and $k\ge8/9$. Consequently $2r^{3/2}\le q\le6r^{3/2}$ and $|Y-1-(2k+2)r|\le9r^2$. At $u=1$ one has $Y-1\ge4r$ and $z=1$. At $u=1-4r/N$, Taylor's theorem gives
$$
 0\le z-1+4(1-2/N)r\le8r^2,qquad
 |Yz-1|\le40r^2 .
$$
The linear terms cancel. Since $r<2^{-16}$, $Yz$ lies between $1/2$ and 2. At the central endpoint $\det(I-M)\ge r^3$; at the outer endpoint $\det(I-M)\le-r^2$.

Eliminating the local equations at positive pivots expresses the one-charge real determinant as $\det(I-M)$ times a real nonzero factor with constant sign on the interpolation. The other charge gives its conjugate determinant. The determinant from the orthogonal complement is nonzero and has constant positive sign, by the commuting quaternionic symmetry of $\gamma_5D_W$ and the fixed spin convention (equivalently absorb the constant phase from $C$). The real Pfaffian is therefore the real one-charge determinant times a nonzero real analytic factor of constant sign. This follows by taking the positive analytic square root of the nonvanishing squared factor; the identity for real analytic functions extends through interior zeros. Thus precisely one of the two endpoint Pfaffians is negative.

For their sizes, each of the two exceptional transfer steps has norm at most $1+4\sqrt r$ by the row sums of the real symmetric step matrix. Any product of at most $N$ consecutive steps has norm at most $(1+4\sqrt r)^2(1-4r/N)^{-N}\le2$. In the inhomogeneous equation $D_Wv=f$, the step on $(v_+(l-1),v_-(l))$ receives the additional vector $(f_+(l)/b_l,-f_-(l)-(\sin\alpha_l/b_l)f_+(l))$, where $b_l=u+1-\cos\alpha_l$ and $\alpha_l=0,\pm\eta$ is its spatial-3 angle. Its norm is at most $3\|f(l)\|$. The period forcing has norm at most $6\sqrt N\|f\|$. Since $\|I-M\|\le3$, the adjugate formula for a two-by-two matrix bounds $\|(I-M)^{-1}\|\le3/r^3$ at both endpoints. Solving for the initial vector and propagating gives $\|v\|\le64N\|f\|/r^3$ in the cyclic two-spin norm. Together with (2) every original singular value is at least $g$.

## Physical probability of the two neighborhoods

In either endpoint's product of fundamental quaternion chord balls of radius $\rho$, every adjoint rotation changes in norm by at most $2\rho$. The full Dirac change is at most $8\rho<g/2$, so the sign is fixed and $|p|\ge(g/2)^{6V}$. The exponent counts the $6V$ skew pairs. On all gauge fields $|p|\le9^{6V}$; hence $Z_{\rm abs}\le9^{6V}$. For a single normalized Haar quaternion the chord ball contains all polar angles $x\le\rho$, of measure $(2/\pi)\int_0^\rho\sin^2x\,dx\ge8\rho^3/(3\pi^3)>\rho^3/16$.

At the homogeneous baseline $S_W/4=V[d^2/2+2d\sin^2(\phi/2)]$. The fundamental links at either endpoint differ from the baseline by at most $4\sqrt r$ in chord. A plaquette product changes in norm by at most four times the largest link change; the normalized fundamental trace has norm one as a functional. The $6V$ plaquettes therefore cost at most $V(96\sqrt r+24\rho)$ in additional $S_W/4$ throughout the balls. Multiplication of these lower bounds yields (1). The gauge orbits need no gauge fixing. The relative size and signed Ward projection of the remaining fields are open.

For the chosen phase, the first two action terms in (1) sum to at most $13d^2+10\pi d^{3/2}/N+2\pi^2d/N^2$, by $\sin(\phi/2)\le\phi/2$. Hence the exponent paid for the Wilson action is at most $C\beta V(d^2+d/N^2)$ at every cutoff in this note.

## A stronger negative-sector bound near the fixed physical search endpoint

Now take $\beta=4\log N$. The [smooth adjoint flux proof][flux] constructs actual fundamental links with two planes of opposite charged-line fluxes, temporal antiperiodicity, and $2N^2$ center-defect plaquettes. It computes the negative sign by the lattice index theorem at $m=-1/N$ for all sufficiently large $N$. Its spectral bound at $m=-d$ is $d-42\epsilon$ for $0<d\le1$, with $\epsilon=2\sin(\pi/N^2)$. Consequently on the entire interval $84\epsilon\le d\le1/5$ the baseline sign is negative and its singular floor is at least $d/2$. For large $N$ the connecting interval to $1/N$ also lies above $42\epsilon$. This use of the established index input is asymptotic; (1) covers the finite prefix and arbitrarily smaller $d$.

Give each of the $3V+1$ independent fundamental links in a rooted spanning-tree gauge a chord ball of radius $b=c\min(d,\beta^{-1/2})$ about this field in the same gauge, for fixed $0<c<1/64$. Successive Haar changes of variable integrate out the $V-1$ tree rotations with mass one. All plaquette traces, the singular spectrum and the Pfaffian sign are gauge invariant. Relative to the baseline the operator changes by at most $8b$, so every singular value remains above $d/4$ on each such field. The older [all-field count][count] bounds the fraction of singular pairs below $u\le1$ by $C[N^{-4}+(u+d)^2]$. Using the floor to integrate the count gives
$$
 \frac{1}{6V}\sum_{\substack{i\\\text{singular pairs}}}\log^+(1/\sigma_i)
 \le C\int_0^{\log(4/d)}
       [N^{-4}+(e^{-v}+d)^2]\,dv\le C' .
$$
Here $N^{-4}\log(4/d)$ is bounded since $d\ge84\epsilon$, and $d^2\log(4/d)$ is bounded on the displayed range. Thus $|p|\ge e^{-CV}$. At an ordinary plaquette the fundamental distance from the identity is at most its baseline $C/N^2$ plus $4b$. Its normalized plaquette defect is half the squared chord. A center-defect plaquette costs at most two. Hence $S_W/4\le C(Vb^2+N^2)$ on the whole tube.

The integral of the negative absolute weight is at least $(b^3/16)^{3V+1}\exp[-CV-C\beta N^2]$. The absolute vacuum is at most $9^{6V}Z_{\rm g}$, where the [open temporal-chain estimate][pressure] gives $Z_{\rm g}\le(C\beta^{-3/2})^{3V-3N^3}$. Combining the powers, with $\log^+(x)=\max(0,\log x)$, gives
$$
 \log\Pr_{\rm abs}(p<0)
 \ge -C V-3(3V+1)\log^+\!\frac{1}{d\sqrt\beta}
     -C\beta N^2-\frac{9N^3+3}{2}\log\beta .                        \tag{3}
$$
For each fixed $\kappa>0$ this yields $\Pr_{\rm abs}(p<0)\ge e^{-C_\kappa N^4}$ if $d\sqrt\beta\ge\kappa$, in particular at $m=-1/2592$ for all sufficiently large $N$. At the running $d=3/(25\log N)$ equation (3) recovers the previously proved lower coefficient $-9/2$ at speed $N^4\log\beta$. The earlier [curvature probability theorem][curvature] treats tubes narrower than $\beta^{-1/2}$ in that scaling. The radius used here reaches $c/\sqrt\beta$ at a fixed negative mass. At $d=12/(25\beta)$ the [conditional angular-forest theorem][forest] also bounds $\Pr_{\rm abs}(p<0)\le C e^{-c\beta^2}$ for all sufficiently large compatible cutoffs: outside the exceptional boxes the physical Pfaffian is positive, and their total absolute vacuum mass is bounded in the original normalization. The theorem permits $d\beta\le4803/10000$, whereas this running choice has $d\beta=4800/10000$. The new finite lower bound in (1) also applies before the asymptotic estimates take effect. These are vacuum weights; their signed clover insertions are required for the B08 numerator.

A distinct OpenAI Codex reviewer checked the homogeneous gap, the two real endpoint determinants, the choice of phase on the full mass range, the flux continuation and the spanning-tree measure.

[Exact period and price checks](check_negative_pfaffian_probability.py) · [Physical normalization and crossing fields](negative_mass_zero_pair.md)

[donor]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21

[flux]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/negative_flux_pfaffian.md
[count]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/physical_low_rank.md
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md
[curvature]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/adjoint_curvature_small_ball.md
[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/conditional_angular_forest.md
