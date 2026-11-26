# The bare real-momentum pole of the regulated Wilson determinant

Fix a simple source gauge group $G$, a bare Wilson jar $H$ satisfying $H.\mathrm{grey}$ and $H.\mathrm{fees}\,\sigma\,A$ with $\sigma>0$, and a basis color $b\in G.\mathrm{ColorIndex}$. Take $0<\mu\le 1$, real $k\in[-\pi,\pi]^4$, and $\mu\le r=\mathrm{flay}(k)=|k|$. The external momentum is $p=t\,\mathrm{step}(0)$ and the external link direction is $1$. Here $k_0,k_1$ are the source Fourier components along those axes. Every constant below is independent of $k,\mu,b$. This calculation specializes to the genuine startup Wilson operator $\mathrm{amena}\,\mu\,G\,H.\mathrm{cast}$.

## Actual symbols and insertions

For either bare fiber, zero or one forms, the zero-background inverse propagator is $\mathrm{throne}(\mu,k)$ times its identity. For a real momentum $q$, its expression in the scalar argument $s=\mathrm{stone}(q)$ is

$$
s=4\sum_{\substack{j\in\{0,1,2,3\}\\\mathrm{Euclidean\ axes}}}\sin^2(q_j/2),
\qquad
\mathrm{throne}(\mu,q)=s+\frac{\mu^{20}}{(s+\mu^2)^9}.
$$

The power follows from $\mathrm{chert}=\mu^2(\mathrm{quarry}+\mu^2)^{-1}$ and $\mathrm{chisel}=\mu^2\mathrm{chert}^9$, where products use the ordered film product. The copies of $\mathrm{chisel}$ in $\mathrm{graniteF}$ are sandwiched by the constant coordinate selectors $\mathrm{dasher}(j)$ and their transposes. This inserts the very same ghost regulator on each vector diagonal entry, with zero off-diagonal entries, for the symbol, one insertion and two insertions. The unregulated vector operator is $\mathrm{granary}(G,H.\mathrm{cast})$. [Definitions of the operators](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Lattice.lean#L322-L333) · [Coordinate selectors](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/AuxReferences.lean#L198)

Write $x=\mathrm{stone}(k)$ and $y=\mathrm{stone}(k+p)$. The ghost vertex below carries incoming momentum $k$, outgoing momentum $k+p$, and the adjoint matrix $\mathrm{tintX}(b)$. The reversed insertion has the same matrix since $p_1=0$. With the October convention $\mathrm{Exterior.q}(k)_1=e^{ik_1}-1$, the two lattice phases in the original lemma $\mathrm{recordStand}$ give

$$
\mathrm{quarry.spot}
=\left[-e^{-ik_1}(e^{ik_1}-1)+(e^{-ik_1}-1)e^{ik_1}\right]\mathrm{tintX}(b)
=-2i\sin k_1\,\mathrm{tintX}(b).
$$

For scalar arguments $x,y$ let $\mathrm{throne}[x,y]$ denote the first divided difference of the displayed scalar function, with its derivative at equal arguments. The left inverse insertion carries $y+\mu^2$, the right one $x+\mu^2$. Inserting into any of the nine ordered inverse factors therefore gives, including $x=y$,

$$
\mathrm{throne}[x,y]
=1-\mu^{20}
\sum_{\substack{j=1,\ldots,9\\\mathrm{inverse\ positions}}}
(x+\mu^2)^{-j}(y+\mu^2)^{-(10-j)}.
$$

Thus $\mathrm{coring.spot}=\mathrm{throne}[x,y]\,\mathrm{quarry.spot}$. The full vector vertex equals $\mathrm{granary.spot}+(\mathrm{throne}[x,y]-1)\,1_{\mathrm{axes}}\otimes\mathrm{quarry.spot}$. The unregulated vector vertex is specified exactly by
$\mathrm{granary.spot}=\mathrm{perigee}+\mathrm{recordingA}$, where the second term denotes the right hand side of the frozen lemma of that name. Its matrix element at external direction $a$, outgoing direction $i$, incoming direction $j$ and outgoing/incoming colors $u,v$ is

$$
\begin{aligned}
&\mathrm{perigee}\big((\mathrm{coord}\,a,b),(\mathrm{coord}\,i,u),(\mathrm{coord}\,j,v);p,k\big)\\
&+\big[e^{ik_i}\,\mathrm{deer}(i,a)(e^{-ik_j}-1)
 -(e^{i(k_i+p_i)}-1)e^{-i(k_j+p_j)}\,\mathrm{deer}(j,a)\big]\,
 \mathrm{tintX}(b)_{uv}.
\end{aligned}
$$

Here $\mathrm{deer}$ tests equality of axis labels and $\mathrm{perigee}$ is the source sum of the third Wilson-plaquette variations over the six unoriented axis pairs. The symbol and its first vertex agree for every $H$ with the stated bare hypotheses on real momenta. [Ghost and gauge-fixing vertices](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Leading.lean#L66-L138) · [Plaquette vertex](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L233-L236) · [Bare identification](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L288-L290) · [Ordered product and inverse](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Syntax.lean#L204-L217)

The trace of $\mathrm{tintX}(b)^2$ is $-G.\mathrm{casimir}$. Both propagators are scalar. The exact regulated ghost bubble, before any external derivative or determinant weight, is

$$
\operatorname{tr}(\mathrm{lowerJet}_{\mathrm{ghost}})(t)
=\frac{4G.\mathrm{casimir}\,\sin^2 k_1\,\mathrm{throne}[x,y]^2}
{\mathrm{throne}(\mu,k)\,\mathrm{throne}(\mu,k+p)}.
$$

## Uniform derivatives on the annulus

For $|t|\le r/4$, the Euclidean norm of the real vector with components $2\sin((k_j+p_j)/2)$ differs from its value at $t=0$ by at most $|t|$. The inequalities $2|u|/\pi\le2|\sin(u/2)|\le|u|$ for $|u|\le\pi$ at the unshifted point give

$$
(2/\pi-1/4)^2r^2\le y\le (5r/4)^2,
\qquad
|y'|=2|\sin(k_0+t)|\le 5r/2,
\qquad |y''|\le2.
$$

The same bounds apply at $k-p$. For $j=0,1,2$ one has $r^j|\partial_t^j(y-|k+p|^2)|\le Cr^4$, since $|2-2\cos u-u^2|\le |u|^4/12$, $|2\sin u-2u|\le |u|^3/3$, and $|2\cos u-2|\le u^2$. For every integer $m\ge1$, the first two derivatives of $(y+\mu^2)^{-m}$ are

$$
-m y'(y+\mu^2)^{-m-1},\qquad
m(m+1)(y')^2(y+\mu^2)^{-m-2}-m y''(y+\mu^2)^{-m-1}.
$$

Hence $r^j|\partial_t^j(y+\mu^2)^{-m}|\le C_m r^{-2m}$. Substitution into the nine terms gives

$$
r^j|\partial_t^j(\mathrm{throne}[x,y]-1)|\le C(\mu/r)^{20},\qquad
r^j|\partial_t^j(\mathrm{throne}(\mu,k+p)-y)|\le Cr^2(\mu/r)^{20}.
$$

The real lower bounds $\mathrm{throne}(\mu,k+p)\ge y$ and $|k+p|^2\ge (3r/4)^2$ justify the inverse differentiation in each fiber. Writing the inverse difference as the symbol difference divided by the product of the two symbols gives

$$
r^j\left|\partial_t^j\left(\frac{1}{\mathrm{throne}(\mu,k+p)}-\frac{1}{|k+p|^2}\right)\right|
\le Cr^{-2}\big[r^2+(\mu/r)^{20}\big].
$$

The unregulated ghost one-vertex differs from $-2ik_1\,\mathrm{tintX}(b)$ by at most $C r^3$. For the fixed bare vector vertex, the constant Taylor term at $(p,k)=(0,0)$ vanishes. Its first Taylor polynomial is the frozen $\mathrm{vectorC}$ in the source's $\mathrm{vectorPing}$. All second derivatives are bounded on the compact momentum range: the explicit $\mathrm{perigee}$ is a finite sum of products of phases and the second term above has the same property. Taylor's formula applied to the value and the first derivative, followed by the second derivative bound itself, gives the error at $p=t\,\mathrm{step}(0)$ and at the reverse insertion,

$$
r^j\|\partial_t^j(\mathrm{granary.spot}-\mathrm{vectorC})\|\le Cr^2,\qquad 0\le j\le2.
$$

The continuum linear vertex and the corresponding actual vertex have scaled derivatives bounded by $Cr$. The additional regulated vertex is bounded after scaling by $Cr(\mu/r)^{20}$. In the ordered bubble product $K_1V_1K_2V_2$ each inverse contributes $Cr^{-2}$ and each vertex $Cr$. Subtract the continuum product by replacing the four factors in their original order. Each difference contributes its relative bound above. Applying the ordinary product rule twice and taking the fixed-dimensional trace gives

$$
\begin{aligned}
\left|\frac{d^2}{dt^2}\big(\operatorname{tr}\mathrm{lowerJet}_{\mathrm{ghost}}
 -\operatorname{tr}\mathrm{haloC}_{\mathrm{ghost}}\big)(0)\right|
&\le C r^{-4}\big[r^2+(\mu/r)^{20}\big],\\
\left|\frac{d^2}{dt^2}\big(\operatorname{tr}\mathrm{lowerJet}_{\mathrm{vector}}
 -\operatorname{tr}\mathrm{haloC}_{\mathrm{vector}}\big)(0)\right|
&\le C r^{-4}\big[r+(\mu/r)^{20}\big].
\end{aligned}
$$

Here $r^2\le2\pi r$ on the cube. These are bare specializations of the bubble comparison $\mathrm{Fleet.haloControl}$, with the displayed stronger real-annulus regulator powers. [Original bulk comparison](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Propagators.lean#L514-L581)

## Two insertions and sign of the pole

For the regulator part $\mathrm{satin}(s)=\mu^{20}(s+\mu^2)^{-9}$, a single two-leg insertion into a power contributes $\mathrm{satin}[x,x]\,\mathrm{quarry.arch}$. Two ordered single insertions have intermediate scalar symbols $y_\pm=\mathrm{stone}(k\pm p)$. Each product retains its matrix order and has coefficient $\mathrm{satin}[x,y_\pm,x]$, the second scalar divided difference with its continuous value at coincidence. The two signs label the two possible insertion orders in the frozen film product. Inserting once gives the nine-term negative sum above without its leading $1$. Inserting twice in one order yields

$$
\mathrm{satin}[x,y,z]=
\mu^{20}\sum_{\substack{i,j,l\ge1,\ i+j+l=11\\\mathrm{ordered\ inverse\ positions}}}
(x+\mu^2)^{-i}(y+\mu^2)^{-j}(z+\mu^2)^{-l}.
$$

There are $45$ triples. At coincident momenta,

$$
\mathrm{satin}[x,x]=-9\mu^{20}(x+\mu^2)^{-10},\qquad
\mathrm{satin}[x,x,x]=45\mu^{20}(x+\mu^2)^{-11}.
$$

Both orders contribute at $p=0$, giving $2\cdot45$ when their single-vertex products coincide. This follows directly by taking the divided difference in the last argument of the first negative sum; it also follows by inserting twice into the nine inverse factors, including both insertions on the same factor. Thus $r^j|\partial_t^j\mathrm{satin}[x,y_\pm,x]|\le Cr^{-2}(\mu/r)^{20}$, $j\le2$. Both adjacent single vertices cost $Cr$ in scaled derivatives. The bare $\mathrm{quarry.arch}$ and vector two-leg vertex have bounded unscaled derivatives through order two on the relevant compact range by their fixed analytic films. Hence the regulator two-leg vertex costs $C(\mu/r)^{20}$ in scaled derivatives. In each tadpole the inverse at $k$ is independent of $t$. Multiplication by this inverse and taking the second derivative yield, in each channel,

$$
\left|\frac{d^2}{dt^2}\operatorname{tr}\mathrm{upperJet}(0)\right|
\le Cr^{-2}+Cr^{-4}(\mu/r)^{20}.
$$

For the continuum trace the numerator is $(-2ik_1)^2(-G.\mathrm{casimir})$ in the ghost sector and $[4(-2ik_1)^2-8t^2](-G.\mathrm{casimir})$ in the vector sector. The common denominator is $r^2(r^2+2k_0t+t^2)$. Their raw second derivatives are therefore

$$
u=8G.\mathrm{casimir}\left(-\frac{k_1^2}{r^6}+\frac{4k_1^2k_0^2}{r^8}\right),
\qquad
4u+\frac{16G.\mathrm{casimir}}{r^4}.
$$

The determinant weights and the second Taylor coefficient give $+\tfrac14\mathrm{tad}_{\mathrm{vector}}''-\tfrac12\mathrm{tad}_{\mathrm{ghost}}''+\tfrac12\mathrm{bubble}_{\mathrm{ghost}}''-\tfrac14\mathrm{bubble}_{\mathrm{vector}}''$. The continuum contribution is

$$
\tfrac12 u-\tfrac14\left(4u+16G.\mathrm{casimir}/r^4\right)
=4G.\mathrm{casimir}\left(\frac{k_1^2}{r^6}-\frac{4k_1^2k_0^2}{r^8}-\frac1{r^4}\right)
=\mathrm{poleVec}(G,k).
$$

Combining the two bubble and two tadpole bounds on the stated bare shell gives

$$
\left|\mathrm{keelRay}\big(\mathrm{amena}\,\mu\,G\,H.\mathrm{cast},b,k\big)-\mathrm{poleVec}(G,k)\right|
\le C\left(\frac1{r^3}+\frac{\mu^{20}}{r^{24}}\right)
\le C\left(\frac1{r^3}+\frac{\mu^2}{r^6}\right).
$$

The last inequality uses $\mu/r\le1$. October's $\mathrm{astronomy}$ proves the latter estimate for the larger $\mathrm{Orion}$ family, including moving $\mathrm{soft}\,3$ deformations with a supplied $\mathrm{HouseWord}$ and fees. Its proof uses $\mathrm{Fleet.tadControl}$ and $\mathrm{Fleet.haloControl}$. The bare divided-difference calculation above uses the scalar zero-background Wilson symbols. [Polarizations and weights](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L124-L210) · [Uniform family](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L243-L296)

The real lattice ghost regulator contribution to the raw second derivative has an independent kernel proof. For $s=\mathrm{stone}(k)>0$, put $m=\mu^2/s$ and $z=\mathrm{stone}(k+p)/s$. The annulus gives $0\le m\le16$. For $a=(1+m)^{-9}$, $b=(z+m)^{-9}$, $v=m^{10}$, let $h$ be the same ordered nine-term sum of inverse positions evaluated at $(1+m)^{-1},(z+m)^{-1}$. The exact cancellation of the unregulated term is

$$
\frac{(1-vh)^2}{(1+va)(z+vb)}-\frac{1}{z}
=v\,\frac{z(-2h+vh^2)-b-za-vab}{z(1+va)(z+vb)}.
$$

The rational factor on the right and its first two $z$ derivatives at $z=1$ are continuous in $m\in[0,16]$. Its denominators are strictly positive there. For $r=|k|$, the actual momentum path has $z'(0)=2\sin(k_0)/s$ and $z''(0)=2\cos(k_0)/s$, bounded in absolute value by $32/r$ and $32/r^2$. The prefactor of the raw ghost trace is $4G.\mathrm{casimir}\,\sin^2(k_1)m^{10}/s^2$. Since $s\ge r^2/16$, the twice-differentiated regulator contribution is bounded by $C_G\mu^{20}/r^{24}$. This is the registered source observable $\mathrm{flareY}\,2$ of the regulated $\mathrm{lowerJet}$ minus the massless Wilson lattice bubble.

The kernel proof covers the regulated ghost vertex, the two ordered vertices in its bubble, and the second derivative on the real momentum annulus. The fixed vector bubble estimate uses the displayed analytic derivation. The tadpole identities and their kernel checks follow below. The rational-matrix replay checks both orders and coincident arguments in 64 cases. [Ghost annulus proof](OctoberGhostAnnulusPhysical.lean) · [Six axiom reports](ghost_annulus_replay.json) · [Regulated vertex](OctoberBareGhostVertex.lean) · [Exact matrix replay](check_wilson_regulator_divided_differences.py) · [Integrated bare bound](wilson_shell_variation.md)

Integrating the actual transverse ghost error with the source measure and its positive one-half determinant weight gives $C_G\mu^{20}(r^{-20}-R^{-20})/(320\pi^2)$ on $0<\mu\le r\le R\le1$. At zero background the vector regulator is the scalar ghost regulator on each of four diagonal spacetime entries, including both insertion orders. Its two-leg tadpole trace consequently has four copies of the scalar regulator trace. In the bare unregulated ghost arch the two opposite external momenta cancel exactly. [Absolute ghost shell integral](transverse_ghost_shell.md) · [Vector embedding](OctoberBareVectorRegulator.lean) · [Ninth-power insertions](OctoberBareTadpoleInsertions.lean) · [Color trace](OctoberBareRegulatorTadpoleTrace.lean) · [Kernel checks](ghost_shell_and_tadpole_replay.json)

The direct two-leg ghost insertion is independent of the opposite external momenta. In the source product $\mathrm{quarry}=\mathrm{matina}^{\mathrm{rear}}\,\mathrm{matina}$, each $\mathrm{matina}$ insertion depends only on its incoming momentum. The reversed first insertion in each ordered product is evaluated at $-(k+p-p)=-k$ or at $-(k-p+p)=-k$. Consequently

$$
\mathrm{quarry.arch}(b,c,-p,p,k)=\mathrm{quarry.arch}(b,c,0,0,k).
$$

For $x=(\mathrm{stone}(k)+\mu^2)^{-1}$ and $y_\pm=(\mathrm{stone}(k\pm p)+\mu^2)^{-1}$, the two ordered coefficients in the regulator have the polynomial

$$
P(y)=\mu^{20}\left(9x^{10}y+8x^9y^2+7x^8y^3+6x^7y^4+5x^6y^5+4x^5y^6+3x^4y^7+2x^3y^8+x^2y^9\right).
$$

The regulator trace equals $-9\mu^{20}x^{10}$ times the constant direct ghost trace plus $4G.\mathrm{casimir}\,\sin^2 k_1[P(y_+)+P(y_-)]$. `OctoberBareTadpoleInsertions.lean` proves both ordered coefficients and the constant direct arch, and `OctoberBareRegulatorTadpoleTrace.lean` proves this exact reduction. `OctoberBareVectorRegulator.lean` proves that each of the four vector axes contributes one scalar regulator trace. The determinant weights give $4/4-1/2=1/2$ times the ghost regulator trace. These eight modules passed Lean 4.32.0 with the three standard axioms. The direct arch and both ordered products also passed 64 independent rational matrix evaluations. The full vector bubble and combined sharpened determinant estimates above are paper derivations.

Write $s=\mathrm{stone}(k)$ and $q(t)=s+2[\cos k_0-\cos(k_0+t)]$. The repeated-node scalar derivatives are

$$
\left.\frac{d}{dq}P\!\left((q+\mu^2)^{-1}\right)\right|_{q=s}=-165\,\mu^{20}x^{12},
\qquad
\left.\frac{d^2}{dq^2}P\!\left((q+\mu^2)^{-1}\right)\right|_{q=s}=990\,\mu^{20}x^{13}.
$$

Since $q'(0)=2\sin k_0$ and $q''(0)=2\cos k_0$, the two routings $q(t),q(-t)$ have equal second derivatives after composition. The unregulated direct trace is constant and the vacuum inverse is independent of $t$. The full scalar tadpole therefore obeys

$$
\left.\frac{d^2}{dt^2}\operatorname{tr}\mathrm{upperJet}_{\mathrm{ghost}}\right|_{t=0}
=
\frac{8G.\mathrm{casimir}\,\sin^2 k_1\,\mu^{20}}{s+\mu^{20}x^9}
\left(3960 x^{13}\sin^2 k_0-330x^{12}\cos k_0\right).
$$

Using $s\ge r^2/16$, $x\le16/r^2$ and $|\sin k_j|\le r$ gives the explicit bound
$$
\left|\left.\frac{d^2}{dt^2}\operatorname{tr}\mathrm{upperJet}_{\mathrm{ghost}}\right|_{t=0}\right|
\le |G.\mathrm{casimir}|\left(31680\cdot 16^{14}+2640\cdot 16^{13}\right)
\frac{\mu^{20}}{r^{24}} .
$$

The two identities for the actual scalar tadpole, including the explicit annulus constant, have warning-free kernel proofs in `OctoberBareRegulatorTadpoleDerivative.lean`. Independent evaluation of the original four-state matrix inverse power in $\mathbb Q[t]/(t^3)$ verified 36 cases of the differentiated formula.

For the fixed vector two-leg term, $\mathrm{Play}(\mathrm{granary}(G,H.\mathrm{cast}),\sigma)$ follows from the fees of $H$ and the two gauge-fixing films. Its traced two-insertion symbol at $(-p,p,k)$ is real analytic jointly in $(p,k)$. The second derivative in the direction $(\mathrm{step}(0),0)$ has a finite common bound over the compact cell and the finite color and axis indices. Multiplication by the positive, momentum-independent-in-$t$ vacuum inverse contributes at most $16/r^2$. Thus, for a constant $B$ fixed by the unregulated vector film, and $K_G=|G.\mathrm{casimir}|(31680\cdot16^{14}+2640\cdot16^{13})$, the two tadpoles satisfy

$$
|\mathrm{tad}_{\mathrm{vector}}''|
\le \frac B{r^2}+4K_G\frac{\mu^{20}}{r^{24}},
\qquad
\left|\tfrac14\mathrm{tad}_{\mathrm{vector}}''-\tfrac12\mathrm{tad}_{\mathrm{ghost}}''\right|
\le \frac B{4r^2}+\frac{K_G}{2}\frac{\mu^{20}}{r^{24}}.
$$

Here $\mathrm{tad}_{\mathrm{vector}}''$ is the fixed unregulated vector arch, differentiated twice and multiplied by the common vacuum inverse, plus $4\mathrm{tad}_{\mathrm{ghost}}''$. The second derivative kills the constant direct ghost arch. `OctoberBareVectorTadpole.lean` proves both full vector bounds for the original `upperJet` and the fixed-vector-arch bound. Its clean kernel replay and the scalar derivative replay use only propositional extensionality, classical choice and quotient soundness.

[Four kernel checks](regulator_tadpole_derivative_replay.json) · [Exact truncated-polynomial check](check_wilson_tadpole_derivative.py)

On the submitted annulus $\mathrm{orbShell}(\mu)=\{k:\mu<|k|\le1\}$, the source measure is $\mathrm{cartWeight}\,d^4k=(2\pi)^{-4}d^4k$. The two radial majorants have the exact integrals

$$
\frac{2\pi^2}{(2\pi)^4}\int_\mu^1 r^3 r^{-2}\,dr
=\frac{1-\mu^2}{16\pi^2},
\qquad
\frac{2\pi^2}{(2\pi)^4}\int_\mu^1 r^3\mu^{20} r^{-24}\,dr
=\frac{1-\mu^{20}}{160\pi^2}.
$$

The norm of the normalized determinant-weighted tadpole integral is at most

$$
\frac{B(1-\mu^2)}{64\pi^2}+
\frac{K_G(1-\mu^{20})}{320\pi^2}.
$$

The vector, ghost and determinant-weighted tadpole shell integrals therefore each have coefficient zero after division by $\log(\mu^{-1})$ and passage to $\mu\downarrow0$. The kernel proof in `OctoberBareTadpoleShell.lean` establishes Bochner integrability of both original channels and all three limits for the half-open annulus used in the frozen determinant. [Source radial measure and annulus](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L169-L215)

[Annular tadpole proof](OctoberBareTadpoleShell.lean) · [Kernel receipt](tadpole_shell_replay.json)
