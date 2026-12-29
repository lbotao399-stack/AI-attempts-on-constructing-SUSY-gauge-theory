# The exact weak-coupling laws of the two matched massless actions

For the [original and range-two vertices](sqcd_matching.md) the finite compact integral has four different limits depending on the representation. In particular, above a threshold its leading density on the regular D-flat cone is exactly a ratio of finite momentum products. The calculation here includes the singular strata, the four harmonic gauge directions per generator, the full spin integral and the logarithmic endpoint laws.

This is a limit at **fixed** even side $N$ with all four spin signs antiperiodic, followed in a separate step by a study of large $N$. The coupling is not taken along a predetermined interacting running trajectory.

## 1. Inputs, constants and observables

Take the measure and scalar normalization of [Stability](sqcd_stability.md), with $v=g\phi$, $d=\dim G$, $n=\dim_{\mathbb C} E$. Take any of the following.

* The paired unitary, orthogonal-vector or symplectic theories in [Power sections 4–5](sqcd_power.md#4-all-ranks-and-flavor-numbers-for-paired-quarks), with the specified conventions on covers and flavors.
* Any of the three classes of [adjoint theories](adjoint_power.md) on a compact simple algebra.
* Any compact group and matter satisfying [the sufficient high-multiplicity hypotheses](adjoint_power.md#4-a-sufficient-many-flavor-theorem-for-any-compact-group).

The relevant common facts are these. All models have no fixed matter at the infinitesimal level and no ineffective infinitesimal center. They have the concentration of [Power section 6](sqcd_power.md#6-what-the-strict-inequalities-buy-on-the-lattice) and $e=\max(0,E_*)$ with $E_*=2n-6d$. When $E_*\ge0$ there are fully broken moment zeros, all commuting scores are strictly lower, and every nonzero moment zero with positive-dimensional stabilizer has an effective residual pair with positive **reduced** power equal to its reduced $2n'-6d'$ and no logarithm. Effectiveness here means injective infinitesimal action on the residual matter. In the classical cases this follows from the residual modules in Power and the strict positivity of their powers at those points. These properties, rather than a classification of holonomies as toral, are what the proof uses.

Let $V=N^4$, $r_N=3(V-1)d$. Write $K(p)=4\sum_\nu\sin^2(p_\nu/2)$ and $\det' K$ for the product of its nonzero values on the periodic grid for **one** color. Write $p_N>0$ for the one-color free spin Pfaffian at identity, including its auxiliary. Use the flat set $\mathcal O$ of Power section 6 with its induced volume. The group volume refers to the link metric in [Regulator](regulator.md). Define
$$
 \begin{aligned}
 C_N &=\frac{\operatorname{vol}\mathcal O}{(\operatorname{vol}G)^{4V}}\,
       \frac{V^{2d+n}}{\pi^n}
       \frac{(2\pi)^{r_N/2}p_N^{d+n}}{(\det'K)^{3d/2+n}},\\
 D_N &= C_N(2\pi/V)^{2d}(\pi/V)^{d/2},\\
 \mathcal C&=\{z\in E:\mu(z)=0,\ \det M(z)>0\},
              \qquad M(z)=2\operatorname{Re}\big(Y(z)Y(z)^\dagger\big),\\
 F_N(x)&=\exp\{V(2I_1 x-I_2 x^2)\}
       \frac{\prod_{p\ {\rm AP}}(1+x X(p))^2}
            {\prod_{p\ {\rm per},\ p\ne0}(1+x/K(p))^2}.
 \end{aligned}                                                           \tag{1}
$$
Use $Y,X,I_1,I_2$ with the chosen filter parameter in [Matching (1)–(3)](sqcd_matching.md#1-what-to-put-in-the-integrand). All scalar volumes below are Euclidean for $\operatorname{Re}z^\dagger z'$ with **no** further factor of $\pi$. Write $d\Sigma$ for induced area, including on a unit section where indicated. The regular set $\mathcal C$ uses zero **infinitesimal** stabilizer and can have finite stabilizers. It has real dimension $2n-d$. Indeed
$$
  \|A z\|^2=\tfrac12 A^T M(z) A,\qquad
        d\mu_z d\mu_z^*=2 M(z).                                         \tag{2}
$$
The first equality uses the Lie coordinates, the second uses the stated real scalar metric. In particular the normal space at $z\in\mathcal C$ is $\operatorname{im}d\mu_z^*$.

Here are the observables for every law below. The leading flat link is sampled with normalized induced volume on $\mathcal O$. In its parallel adjoint and matter frames from a fixed root, use

* $F_g$, the cutoff plaquette logarithm over $g$ as in [Localization](localization.md), and all continuous unscaled link coefficients,
* $v$, $\mathcal D_U\phi$, $\mu(v)/g$, with $\mathcal D_U$ the forward link difference,
* arbitrary finite ordered spin rows of the physical and algebraic fermions, evaluated by the exterior rule.

The limit prescriptions give every joint polynomial moment of these variables after division by the original $Z$. Extra coordinates described by a probability law may be tested by bounded continuous functions. The proof gives convergence also against continuous bounded tests of the bosonic variables. No moment of an unbounded rescaled modulus is inferred solely from weak convergence. The unsigned vacuum normalization $Z_{\rm abs}$ has the **same** leading asymptotic as the displayed $Z$ in every case.

Write $y$ for a real, divergence-free, zero-mean link field and $w$ for a complex, zero-mean site field. Denote by $d_0,d_1$ the periodic coboundaries. Their joint free Gaussian has exponent
$$
                   -\tfrac12\|d_1 y\|^2-\|d_0 w\|^2 .
$$
For a background $z$ denote by $P_z$ the normalized fermionic Gaussian on the original box at identity represented links and constant $v=z$, **including** the $1/\sqrt2$ Yukawa coefficient with this $z$, both auxiliary fields and the selected filter. Its empty unnormalized coefficient is $p_N^{d+n}\prod_{i,p\ {\rm AP}}(1+\lambda_i X(p))^2>0$ with $\lambda_i$ the eigenvalues of $M(z)$, for $z$ on the cone, by [Matching (4)](sqcd_matching.md#2-derivation-with-the-actual-half-overlap). It is this limiting Gaussian that can be divided pointwise.

For the following statements take normal coordinates near $\mathcal O$, writing the links as $\exp(B+Y_1)U^0$, with $B\in\mathfrak g^4$ constant per site and $Y_1$ divergence-free of mean zero. Write $v=z+\xi$ with $z$ the scalar mean in that frame. These coordinates need only be used on the tube. Their complement is negligible with all the allowed insertions. The normal variables $Y_1/g,\xi/g$ will be $y,w$ in the limit.

## 2. Below the threshold

Assume $E_*<0$ and exclude the one-pair Abelian exception of section 5. With $[b,b]=([b_\mu,b_\nu])_{\mu<\nu}$ define
$$
   J_0=\int_{\mathfrak g^4\times E}
       \exp\{-\tfrac12\|[b,b]\|^2-\|b t\|^2-\tfrac12\|\mu(t)\|^2\}\,db\,dt .
$$
This integral is finite by [Power (1)](sqcd_power.md#1-a-recursive-volume-rule), because $e=l=0$. In particular strict quadratic confinement in the scalar alone is unnecessary. Then
$$
       Z \sim C_N N^{-4d-2n} J_0\, g^{(3V-1)d-n}.                      \tag{3}
$$
Use the normalized law in $J_0$ for $(N B/\sqrt g,N z/\sqrt g)\to(b,t)$, independently of the free $y,w$ and $P_0$. The replacements are
$$
 \begin{aligned}
        F_g&\longrightarrow d_1 y+N^{-2}[b,b],&
        v&\longrightarrow0,\\
        \mathcal D_U\phi&\longrightarrow d_0 w+N^{-2} b t,&
        \mu(v)/g&\longrightarrow N^{-2}\mu(t).
 \end{aligned}                                                          \tag{4}
$$
Here $N z/\sqrt g$ is $N\sqrt g$ times the original scalar mean. These four limits retain the correlations between the three quadratic constant-mode observables. The scalar direction along a zero of the D-term can have a heavy tail.

## 3. Above the threshold

For $E_*>0$,
$$
 \boxed{\displaystyle
      Z\sim D_N\, g^{(3V+2)d-2n}\,\mathcal J_N,\qquad
      \mathcal J_N=\int_{\mathcal C}
        \frac{\prod_{i=1}^d F_N(\lambda_i(z_0))}
             {(\det M(z_0))^{5/2}}\,d\Sigma(z_0).}                      \tag{5}
$$
In particular $0<\mathcal J_N<\infty$. Sample $z_0$ by the normalized measure in (5). On compact regular charts use the closest point $z_0$ to $z$, take $(z-z_0)/g\to\nu$ in its real normal space, $B/g\to\beta$, and put $a=y+\beta$. Conditional on $z_0$, sample $P_{z_0}$ and a real Gaussian for $(a,w,\nu)$ with exponent
$$
  -\tfrac12\|d_1 a\|^2-\|a z_0\|^2-\|d_0 w\|^2
         -\tfrac12\sum_x\|d\mu_{z_0}(w_x+\nu)\|^2 .                   \tag{6}
$$
The constant $\nu$ is a value per site as is $\beta$. The replacements are
$$
 \begin{aligned}
         F_g&\longrightarrow d_1 a,& v&\longrightarrow z_0,\\
         \mathcal D_U\phi&\longrightarrow d_0 w+a z_0,&
         \mu(v_x)/g&\longrightarrow d\mu_{z_0}(w_x+\nu).
 \end{aligned}                                                          \tag{7}
$$
Thus the limiting scalar mean is of order $1/g$ in the original variables. The gauge, fermion and normal scalar masses depend on it. The scalar measure in (5) is on the embedded cone, **before** taking any quotient by constant gauge transformations. In particular a gauge-invariant observable is integrated there with its orbit volume already present.


## 4. The logarithm at equality

If $E_*=0$, set $\mathcal S_1=\{z_0\in\mathcal C:\|z_0\|=1\}$. Then
$$
 \boxed{\displaystyle Z\sim
      \tfrac12 D_N\,g^{(3V+2)d-2n}\log(1/g)\,
                 \int_{\mathcal S_1}\frac{d\Sigma(\theta)}
                                     {(\det M(\theta))^{5/2}} .}      \tag{8}
$$
The angular integral is positive and finite. The logarithm of the norm of the original scalar mean, divided by $\log(1/g)$, tends to a uniform variable on $[1/2,1]$. It is independent of the angle $\theta$ sampled by normalized area with the displayed weight and of all remaining random data.

More precisely use the nearest regular point $z_0=r\theta$ as in section 3 wherever its local chart applies, and take $r B/g\to\beta$, $r(z-z_0)/g\to\nu$. Conditional on $\theta$ the two variables have joint Gaussian exponent
$$
                 -V\|\beta\theta\|^2-\tfrac V2\|d\mu_\theta\nu\|^2 .    \tag{9}
$$
The other columns are free $y,w$ and $P_0$, mutually independent and independent of these variables. The replacements are
$$
      F_g\longrightarrow d_1 y,\quad v\longrightarrow0,\quad
      \mathcal D_U\phi\longrightarrow d_0 w+\beta\theta,\quad
      \mu(v)/g\longrightarrow d\mu_\theta\nu .                        \tag{10}
$$
The closest-point assertion in this and the preceding section is local on compact regular charts. It describes the joint distribution by exhaustion and does not require a globally defined projection through singular points.

## 5. The Abelian logarithm below equality

This is $U(1)$ with one pair or the rank-two orthogonal vector with one flavor and the covers in Power. Here $d=1$, $n=2$. Let $\kappa>0$ be the magnitude of the infinitesimal charge of a unit gauge generator. It obeys $\|Bz\|^2=\kappa^2|B|^2\|z\|^2$, and is $1/\sqrt2$ for the unitary defining $L$ on $U(1)$. Then
$$
         Z\sim \tfrac12 C_N\, g^{(3V-1)d-n}\log(1/g)\,
                         |S^3|\,(\pi/(V\kappa^2))^2 .                 \tag{11}
$$
In this case the logarithm of the norm of the original scalar mean, divided by $\log(1/g)$, tends to the uniform variable on $[0,1/2]$. Set $r=|B|$. Use the limits $B/r\to\beta$ uniform on $S^3$ and $rz/g\to t\in\mathbb C^2$ with density proportional to $\exp(-V\kappa^2\|t\|^2)$. These, the logarithmic variable, the free $y,w$ and $P_0$ are independent. Now
$$
      F_g\longrightarrow d_1 y,\quad v\longrightarrow0,\quad
      \mathcal D_U\phi\longrightarrow d_0 w+\beta t,\quad
      \mu(v)/g\longrightarrow0 .                                        \tag{12}
$$
In (11)–(12) the gauge direction carries the angular law. Substituting the cone measure of (8) at this lower flavor would give the wrong normalization and the wrong observables.

## 6. Reduction to finite shells

We prove the statements with the original weights. By [Stability (2)–(4)](sqcd_stability.md) all ordinary inserted coefficients before division are bounded by a polynomial in $v$ times the bosonic density with decreased positive coefficients. This includes arbitrary fermion minors. For the three energy insertions $F_g,\mathcal D_U\phi,\mu(v)/g$ absorb their powers into the same decrease. Tails in $v$ have relative bound $C e^{-c R^4}$ for $\|v\|>R\ge1$. These statements use the scale (9) of Power. Hence we can first restrict to bounded $v$ and to the indicated tube of $\mathcal O$, at arbitrary small relative error. On the tube shrink its radius if needed and use [Tubes (7)](sqcd_tubes.md#2-application-to-a-finite-set-of-lattice-variables) and the orthogonal coordinates of section 1. With $Y_1=g y$, $\xi=g w$, a majorant on a fixed scalar ball is a constant times
$$
 g^{r_N-2n}
     e^{-c_N(\|y\|^2+\|w\|^2)}
     e^{-c_N\mathcal A(B,z)/g^2}\,dB\,dz\,dy\,dw\,d\sigma(U^0).       \tag{13}
$$
The positive constant here can depend on the ball. The last two Euclidean measures are on the perpendicular spaces, and $d\sigma$ is induced volume. Boundedness of the integral in units of the asserted answer follows from Power (1). The factor $g^{r_N-2n}$ includes the rescaling from $v$ to the original $\phi$. In particular $y,w$ can be truncated uniformly on bounded scalar sets. A tail in $\xi$ has no effect on the coefficient.

The harmonic coordinates in the original link metric are $\sqrt V B$. The scalar mean coordinate is $\sqrt V z$. The volume factor besides $g^{r_N-2n}$ is
$$
        \frac{V^{2d+n}}{(\operatorname{vol}G)^{4V}\pi^n}
          \;dB\,dz\,dy\,d\gamma_{n(V-1)}(w)\,d\sigma(U^0)
$$
times a smooth normal Jacobian tending to one with the link normal, where $d\gamma_k$ divides complex Lebesgue measure by $\pi^k$. The free perpendicular integrals and the free Pfaffian now give the factors in $C_N$. Indeed at each nonzero momentum the gauge symbol on the divergence-free space is $K$ with multiplicity three per color. The real periodic determinant counts conjugate momenta with their real multiplicities. For insertions we retain the normalized Gaussian variables.

In section 2 take $B=\sqrt g\,b/N$, $z=\sqrt g\,t/N$. The Jacobian adds $g^{2d+n}N^{-4d-2n}$. On fixed bounded sets expansion of the Wilson price, scalar hops and moment as in [Coupled box section 3](coupled_box.md#3-the-leading-coefficient) gives exactly (4). Constant terms are orthogonal to the differences, $V=N^4$, the extra scalar term $P(v)$ tends to zero and the filter multiplies a vanishing Yukawa background. The rescaled majorant from (13) is integrable by $e=l=0$. This gives (3) and (4), with the same argument for the absolute normalization.

## 7. Regular and singular parts of a shell

Assume next $E_*\ge0$. For an annulus $1\le\|(B,z)\|\le2$ consider the measures
$$
                 \epsilon^{-5d}e^{-c\mathcal A(B,z)/\epsilon^2}
                                               \,dB\,dz,\qquad c>0. \tag{14}
$$
Their total masses are bounded as $\epsilon\downarrow0$. This uses the shell bound in Power sections 2–3 with $R=\epsilon^{-1/2}$, where the **shell** power is $E_*$ and the shell has no logarithm. Indeed $(4d+2n-E_*)/2=5d$. We claim that every weak limit is carried by $B=0,z\in\mathcal C$ in this annulus. The claim includes any fixed enlargement of the annulus staying away from the origin.

A nonzero action is exponentially suppressed. At a zero with $B\ne0$, the strict inequality for (2) of Power suppresses a whole smaller chart by a positive power, even if it has a logarithm. Now take a point $(0,z^*)$ with nonzero stabilizer dimension $h$. Use the slice [Power (5)](sqcd_power.md#3-proof-at-a-moment-zero), writing $b=d-h$. Let $u_{\rm mov}$ be the component of $u$ perpendicular to all infinitesimally fixed matter in the residual module. This **reduced** module has complex dimension $n'$ and $e'=2n'-6h>0$, $l'=0$. On $\|(A,u_{\rm mov})\|<\delta$, (14) assigns mass at most
$$
    C \epsilon^{-5d}\epsilon^{5b}
      \epsilon^{2h+n'} H_{\rm red}(C'\delta/\sqrt\epsilon)
                 \le C''\delta^{e'} \qquad(0<\epsilon\le\delta^2).   \tag{15}
$$
Here the $5b$ quadratic directions are $Y,\eta$, and bounded orbit and fixed matter coordinates cost only the chart constant. The two-sided estimate with any fixed coefficient is sufficient.

Inside a smaller slice chart, points of $B=0$ with **the same stabilizer dimension** must have $A=0,u_{\rm mov}=0$. Indeed the scalar slice is the normal space to the compact orbit of $z^*$ and the closest orbit point is unique for a small tube. A stabilizer must fix that closest point too. Thus in the slice its Lie algebra is contained in the original one and equal to it at equal dimension. Projection onto $N$ gives the assertion. By (15) shrinking an open neighborhood of this set forces zero limiting mass there. Use a countable chart subcover for each positive integer dimension. This proves the claim. It avoids assuming that the area density on $\mathcal C$ is bounded up to a smaller orbit.

For $E_*>0$ the same argument away from the origin applies to (13) after division by $g^{r_N-2n+5d}$. The origin contributes at most $C\delta^{E_*}$ in the limit on $\|(B,z)\|<\delta$ by dilation and Power (1). Thus all the mass can be calculated by compact regular charts. More explicitly every subsequential limit of the positive majorant on bounded sets has the support assertion just proved. On the regular set the following local calculation uniquely determines the density, and finite total mass bounds its integral by exhaustion. The tail estimates of section 6 apply uniformly before removing the bounded sets. These arguments also justify the use of the majorant for signed or complex inserted integrals.


## 8. The normal determinants

On a compact regular chart put $B=g\beta$, $z=z_0+g\nu$ in real normal coordinates. The extra Jacobian is $g^{5d}$ times a factor tending to one relative to $d\beta\,d\nu\,d\Sigma(z_0)$. By (2) and the rank condition the normal cost in the last term of (13) controls $\|\beta\|^2+\|\nu\|^2$ uniformly after narrowing the chart. The energy expansions are now (7). In the scalar difference norm the cross term vanishes by $d_0^* a=0$ and constancy of $z_0$. The normal scalar cross term vanishes by the zero mean of $w$. The original gauge collar tends to its normalized value one. The resulting Gaussian is (6).

The constant gauge integral contributes $(2\pi/V)^{2d}(\det M)^{-2}$ and the real normal scalar integral contributes $(\pi/V)^{d/2}(\det M)^{-1/2}$ by (2). The nonconstant gauge modes give, relative to the free result, three inverse square roots of $1+\lambda_i/K(p)$ for each $i,p\ne0$. For $w$ the exponent is the sum of $\|d_0 w\|^2$ and half the squared norm of the real map $d\mu_{z_0}w$. By (2) its nonzero mass squares are $\lambda_i$, so there is **one more** inverse square root per such $i,p$. This proves the periodic denominator in (1).

The full spin Pfaffian gives the antiperiodic numerator, and $e^{-P(v)}$ gives the exponential, because $Q=M$ on the cone. The spin variables for a normalized insertion are then precisely $P_{z_0}$. This proves (5)–(7), including finiteness and positivity by section 7 and any open regular chart. The factor $(\det M)^{-5/2}$ is necessary even when the nonzero momentum products almost cancel. Integrating with just the induced cone area would omit all five normal factors per generator.

## 9. Summing the logarithmic shells

For either logarithmic case split the radius $\rho=\|(B,z)\|$ into dyadic shells $s\le\rho<2s$ between $\sqrt g$ and a fixed small radius. At $\rho\le 2\sqrt g$ the inner-ball estimate from (13) costs only the power in the answer. On any fixed bounded interval of radii separated from zero there are only boundedly many shells with the same bound. The tail at arbitrarily large scalar is uniformly negligible after logarithmic division by Stability. Thus the coefficient comes from the bulk shells
$$
                      s\to0,\qquad \epsilon=g/s^2\to0.              \tag{16}
$$
Here the two limits may approach at any relative rates. On a shell rescale $(B,z)=s(B',z')$, retaining $Y_1=g y,\xi=g w$. The common bounds from (13) become the shell estimates at parameter $\epsilon$.

For section 4 use (14), with $s^{4d+2n}\epsilon^{5d}=g^{5d}$ because $n=3d$. In regular charts take $B'=\epsilon\beta'$, $z'=z'_0+\epsilon\nu'$. The energy limits on bounded normal coordinates are
$$
        d_1 y,\qquad d_0 w+\beta' z'_0,\qquad d\mu_{z'_0}\nu'.
$$
For example, $[B,B]/g$ is of order $\epsilon$, $B\,\xi/g$ is $O(s\epsilon)$, $Y_1 z/g$ is $O(s)$ and the scalar moment contribution from $w$ is $O(s+g)$. The higher link terms in the plaquette divided by $g$ vanish by the commutator expansion of [Localization](localization.md). The spin integrals and perpendicular scalar and gauge factors therefore tend to their free values. The limiting counterterm is zero. The normal integrals are the constant ones in section 8 with $M(z'_0)$. The same estimates (14)–(15) exclude the singular parts for every sequence (16). Endpoints of the shell have zero mass in the limit, since on the regular cone the radial density is continuous away from zero. This can equivalently be proved using smooth enlarged and shrunken shells.

Write $z'_0=r'\theta$. The area factor is $(r')^{2n-d-1}$ and the determinant contributes $(r')^{-5d}$. This yields $dr'/r'$ in the equality case. In the conditional law set $\beta=r'\beta'$ and $\nu=r'\nu'$, exactly the scales in section 4, giving (9) and (10). The coefficient per shell divided by $g^{r_N-2n+5d}$ is $D_N\log 2$ times the displayed angular integral. Its finiteness follows from (14) by exhaustion on these charts.

In section 5 use $\epsilon^{-4}$ in place of $\epsilon^{-5d}$ in (14). This bounds the shell mass by the exceptional shell score zero in Power. At $B'=0,z'\ne0$ on the zero set the matter score is strictly negative. The surviving set has $B'\ne0,z'=0$. There one can use the exact polar coordinate $r=|B|$ with $z=g t/r$ and $\beta=B/r$. Then
$$
             dB\,dz=g^4\,\frac{dr}{r}\,d\Sigma(\beta)\,dt .
$$
The scalar energy from $\mu(z)/g$ is negligible since $g/r^2\to0$, and the only extra Gaussian is $\exp(-V\kappa^2\|t\|^2)$. For example the majorant on $|B'|\ge1/2$ controls $\|t\|^2$ independently of the radial variable. The shell cut tends to $s\le r<2s$ in units of $s$, giving the same $\log 2$. This proves the per-shell formula leading to (11)–(12).

Finally there are $\log(1/g)/(2\log 2)+O(1)$ shells. Uniformity in the bulk follows from the proof along arbitrary sequences (16), and every shell on a fixed scalar ball has the common power bound. Removing a fixed number near either end costs a vanishing fraction. Equivalently first require $s\le\delta$ and $g/s^2\le\delta$, then let $\delta\downarrow0$. The Riemann sums also give a uniform independent variable $\log(1/s)/\log(1/g)$ on $[0,1/2]$. In section 4 the original mean has magnitude asymptotic to $s r'/g$ on each retained chart. In section 5 it has magnitude $\|t\|/r$, with $\|t\|$ positive and finite almost surely. A small cutoff near $t=0$ can be removed by the Gaussian bound. These are exactly the two claimed laws. The argument used absolute majorants for the full spin minors throughout.


## 10. Checks by a different integration order

For a test of the zero-mode normalizations take $U(1)$ with $f$ pairs, defining metric, $z=(q,p)$, $x=\|q\|^2$, $u=\|p\|^2$. Then $M=x+u$ and $\mu=(x-u)/\sqrt2$ up to a common sign. Use the finite smoothed test integral
$$
  \int e^{-|B|^2}\exp\{-V[ |B|^2(x+u)/2+(x-u)^2/4]/g^2\}
              F_N(x+u)\,d^4 B\,dz .
$$
This tests the harmonic formula with a smooth tube cutoff. It is a separate integral from the full lattice. Integrate $B$ first and put $t=x+u$, $w=x-u$. The result is
$$
 \frac{\pi^2 |S^{2f-1}|^2}{2\cdot 4^f}
       \int_0^\infty\frac{F_N(t)\,dt}{(1+Vt/(2g^2))^2}
       \int_{-t}^t (t^2-w^2)^{f-1} e^{-Vw^2/(4g^2)}\,dw .
$$
For $f\ge2$ the prediction from (5) after removing the common lattice factors is
$$
 g^5 (2\pi/V)^2\sqrt{\pi/V}\,\frac{|S^{2f-1}|^2}{4^f}
                  \int_0^\infty t^{2f-4}F_N(t)\,dt .
$$
Indeed the embedded area is $|S^{2f-1}|^2 4^{-f} t^{2f-3/2}\,dt$ after angular integration. For $f=1$ the logarithm comes from $g^2\ll t\ll g$ and the prediction is $(4\pi^4/V^2)g^4\log(1/g)$. The [radial quadrature](sqcd_limits.py) and [tests](check_sqcd_limits.py) check both laws and the first two moments of the logarithmic variable. Another test builds the bosonic Hessian of $SU(3)$ with five pairs on $2^4$ directly in real coordinates and checks all five constant normal factors and the nonconstant determinants together. These finite checks do not replace the shell proof.
