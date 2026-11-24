# A separated Ward spectator with a strictly positive first logarithmic defect

Use the original signed $32^4$ Wilson ensemble at the [tuned separated Ward root](separated_point_split_ward_mass.md), $t=15$. There is a bounded nonnegative smooth spectator depending only on the three spatial traced windings at time zero for which the same projected temporal Ward residual is strictly positive at sufficiently small coupling. Its leading order, in the normalized units of that Ward matrix, is $1/\log(1/g)$. No contact with the sink variation occurs. This detects finite-cutoff spectator dependence of the measured mass and mixing.

## The regular-flat matrix

Let $\theta=(\theta_0,\theta_1,\theta_2,\theta_3)$ be the four fundamental Cartan angles. In the uniform root gauge the three colors have charges $\alpha=0,+1,-1$. In the [Fourier Ward sum](separated_point_split_ward_mass.md) shift the gluon by $2\alpha\theta/N$ and the contracted gluino by $-2\alpha\theta/N$. Their combined spatial momentum is zero and their time frequencies sum to an antiperiodic physical frequency. The linearized Wilson action on the normal directions at a regular flat gives the projector onto the **covariant** curl. Its components have exactly the earlier $\widehat q\wedge\iota_{\widehat q}/|\widehat q|^2$ form at the shifted gauge momenta. The single neutral zero frequency has zero projector. The clover multipliers use the same shifted momenta because their four corners are covariantly transported to the base site. For a background with flat parallel transports the split endpoints again give $i(\sin k_0+\sin q_0)$, now at the oppositely shifted frequencies. Average the resulting three color matrices with weight $1/3$. Denote these free normal expectations at regular angles by $C^{\rm reg}_{RX}(\theta,m)$. At a singular fermion matrix use its product with the flat Pfaffian by the polynomial minor extension.

For any smooth gauge spectator $J$ supported away from the sixteen central flats in its winding coordinates, ordinary finite-dimensional normal Gaussian integration on the regular flat manifold gives

$$
 \lim_{g\downarrow0}\log(1/g)\, C_{RX}[J](g,m)
 =\frac{\int w(\theta)P_m(\theta)J(\theta)C^{\rm reg}_{RX}(\theta,m)\,d^4\theta}
        {\pi^2 V P_m(I)\prod_{k\ne0\ {\rm periodic\ modes}}\lambda(k)^{-2}}.    \tag{1}
$$
Here the normalized Ward correlation $C$ includes the two actual clovers divided by $3g^2$ and the full signed vacuum. The weight $w$, scalar gauge eigenvalue $\lambda$ and absolute normal constant are those of the [regular-flat response](regular_flat_response.md) and [matched center density](absolute_center_response.md). On a compact regular patch scale normal coordinates by $g$; each clover then converges to its actual normal differential. Gaussian domination also controls two divided clovers and arbitrary fixed mass derivatives of the minor. The angular support is compact away from the central singularities; a finite patch cover proves (1), locally uniformly in the mass. In particular the result holds along the bare root from the fixed-torus theorem.

## Uniform temporal-holonomy sign

Let $m_0\in(-1/5800,-1/6000)$ be the weak-coupling limit of the unweighted bare root. Set each **spatial** fundamental trace equal to zero, so all three charged spatial boundary angles are $\pi$ modulo $2\pi$. The temporal angle is arbitrary. The temporal mixing projection vanishes for all these regular angles by its Clifford trace. We show

$$
                C^{\rm reg}_{\gamma S}(\theta,m_0)>\frac{3}{200000000000}.        \tag{2}
$$
Use $w,u,d_q,E_g,E_f$ and $M$ from the [spatial-mode formulas](separated_ward_refinement.md), with each color's shifted spatial momentum. For the neutral modes, the sole change from the unweighted central result is removal of $A(0)=1/N$ in the spatial zero mode. The unweighted temporal $S$ sum at the limiting root is exactly zero. The neutral regular contribution before the color average is consequently $-d_0(-\delta F_0)/N^4$. Here $-d_0>1/6000$ and $-\delta F_0>49/100$: use $u=1+m_0$, $E_f=-\log u$ and $u^{-16}<(5800/5799)^{16}<1.003$ in (3) of the refinement note.

For a charged mode write $x=e^{2i\alpha\theta_0}$, $r=e^{-NE_g}$, $s=e^{-NE_f}$, $a=e^{-tE_g}$, $b=e^{-(N-t)E_g}$, $c=e^{-tE_f}$, $d=e^{-(N-t)E_f}$. Summing the two image series with twists $x$ and $-x^{-1}$ gives the real part of the temporal $\chi$ weight as

$$
 \frac{4u}{M}\operatorname{Re}H=
 (\operatorname{csch}E_g+\operatorname{csch}E_f)(ac+bd)P
 +(\operatorname{csch}E_g-\operatorname{csch}E_f)(ad+bc)Q,                  \tag{3}
$$
where $\operatorname{csch} E=1/\sinh E$ and

$$
 P=\operatorname{Re}\frac1{(1-r/x)(1+s x)},\qquad
 Q=\operatorname{Re}\frac{x}{(1-rx)(1+s x)}.
$$
Indeed the two gauge images before their common factor are $a/(1-r/x)$ and $bx/(1-rx)$, and the fermion images are $c/(1+sx)$ and $-d/x/(1+s/x)$. The centered time derivative reverses the relative sign of the image pair, as in (3) of the refinement note. The temporal $S$ row is $d_q \operatorname{Re}H$ for this color.

Every charged mode has $w\ge3(1-\cos(\pi/32))>0.014$. Since $\cosh E_f-1\ge w(1+m_0)/(1+m_0+w)$, one has $r,s<1/100$. In fact the last lower bound exceeds $(0.85+1/0.85)/2-1$. Also $E_g>E_f$ by (2) of the refinement note and

$$
 1<\frac{\sinh^2 E_g}{\sinh^2 E_f}\le\frac{(w+2)(1+m_0+w)}{2(1+m_0)}<36.
$$
In (3) the absolute value of the difference of reciprocals divided by their sum is below $5/7$, and $ad+bc\le ac+bd$. From the two denominators $P\ge(1-rs-|r-s|)/[(1+r)^2(1+s)^2]>0.94$ and $(5/7)|Q|<0.74$. Thus $\operatorname{Re}H\ge0$ at every temporal angle. All but the eight lowest charged spatial momenta have some $|q_j|\ge3\pi/32$, giving $1-\cos q_j>0.04$. Equation (2) of that note then gives $d_q>0$ using $u\le7$. For the eight lowest modes, all $|q_j|=\pi/32$. Outward arithmetic in (2) and (3) gives $d_q>-0.000037$ and $\operatorname{Re}H<0.0017$ uniformly in the temporal angle and on the full bracket for $m_0$. To bound both $P$ and $|Q|$ above use $1/[(1-r)(1-s)]$. The exponential factors are integer powers of $1/(\cosh E+\sqrt{\cosh^2E-1})$. [Exact rational and outward interval replay](certify_regular_ward_obstruction.py)

Combining one neutral color and both charged colors gives a lower bound for the three-color mean residual of

$$
 \frac{1}{3N^4}\frac{49}{100\cdot6000}
          -\frac{16}{3N^3}\frac{37}{10^6}\frac{17}{10^4}
             >\frac{3}{200000000000},\qquad N=32.
$$
Compactness of the temporal-angle circle and continuity preserve a strictly positive lower bound for all three spatial fundamental traces in a sufficiently small common neighborhood of zero. Take a nonnegative smooth function of these three time-zero traces, supported in that neighborhood and strictly positive near $(0,0,0)$, as $J$. Its support is regular. The flat Pfaffian $P_{m_0}(\theta)$ is positive there by its free spectrum or the flat sign argument. The angular density is positive and finite there. The limiting unweighted mixing $z_0$ is finite; the regular temporal $T$ row is zero. Equation (1) now gives

$$
 \lim_{g\downarrow0}\log(1/g)\big[C_{\gamma S}[J](g,m_{\rm WI}(g))
                         +z(g)C_{\gamma T}[J](g,m_{\rm WI}(g))\big]>0 .          \tag{4}
$$
The same normal integration for the spectator alone gives $\lim\log(1/g)\langle J\rangle>0$. Thus the residual divided by $\langle J\rangle$ also has a strictly positive limit. This test inserts only time-zero gauge links, so (4) persists with the complete contact prescription of the thermal Wilson identity. It is a statement about the additional separated Ward test at fixed cutoff, without a change of action or a holonomy cut in the physical vacuum.
