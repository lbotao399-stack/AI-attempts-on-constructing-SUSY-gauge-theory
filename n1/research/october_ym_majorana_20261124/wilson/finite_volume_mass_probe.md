# A zero of a Wilson gluino mass probe on each fixed thermal lattice

Wilson–Majorana, B08, [Issue 15](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15). Operator Li Botao. Calculation by OpenAI Codex. Input `a25ea6491ecb34f4d2ba52b31e75d47cc308b63a`.

**Theorem.** Fix a finite periodic spatial lattice and antiperiodic fermionic time of length $N_t\ge2$. There is a gauge-invariant two-gluino renormalization probe with a unique simple bare-mass zero in $|m|<1/2592$ for all sufficiently large finite Wilson couplings $\beta=4/g^2$. The zero depends real analytically on $\beta$ and tends to zero as $\beta\to\infty$. The threshold depends on the lattice. The probe uses a winding spectator. Identification of its zero with the local renormalized soft mass and an estimate at physical running coupling remain open.

## The two-source condition

Use $D_W(m)$, $\bar\lambda=\lambda^T C$ and the ordinary thermal integral with the adjoint temporal seam as in [the Wilson Ward identity, §§1 and 4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a25ea6491ecb34f4d2ba52b31e75d47cc308b63a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md). At a fixed root let $H$ be the fundamental temporal Polyakov loop. Put $z=(\operatorname{tr}_{\mathbf2} H/2)^2$. Fix a smooth nonnegative function $h(z)$ supported in $[1/2,3/4]$ and positive in its interior. This is a bounded gauge spectator in the physical source functional. For the inner product $-2\operatorname{tr}_{\mathbf2}(XY)$, let $n$ be $H-H^{-1}$ divided by its norm. It is smooth on a neighborhood of the support. Choose a tree of lattice paths from the root, with path product $U_{0x}$ transporting adjoint fields back to the root. Write $V$ for the number of sites. For $p=\pi/N_t$, use the source map $u$ from four-spinors to lattice fields given by

$$
 (u\psi)(x)=e^{ipt_x}\operatorname{Ad}(U_{0x}^{-1})n\,\psi,
 \qquad u^\dagger u=V\mathbf1_4.
$$

All row products below include $h$ and extend by zero off its support. Each pair is gauge invariant. Under a temporal center flip, $n$ and both projected rows change sign together and the adjoint paths stay fixed. Denote by $G$ the *unnormalized* spin matrix of the ordered two-source coefficient $h(u^\dagger\lambda)(\bar\lambda u)$, integrated over the full physical Wilson measure. With $s=\sin p>0$ and $w=1-\cos p$ set

$$
 b=\operatorname{Re}\operatorname{tr}_4(i\gamma_0G),\qquad
 m_{\rm probe}=s\,\frac{\operatorname{Re}\operatorname{tr}_4 G}{b}-w.
$$

The two traces use the same source, normalization and gauge integral. The subtraction $w$ is the free Wilson term for this mode. The mass condition is $m_{\rm probe}=0$ when $b\ne0$.

## Contact and interacting mass response

At fixed links, denote the oriented vacuum Pfaffian by $P_m$ and the full ordered unnormalized two-field coefficient by $P_{2,m}$. Both are polynomials in $m$; explicitly $P_{2,m}=P_mD_W(m)^{-1}$ wherever the inverse exists. The Berezin equation gives $D_W(m)P_{2,m}=P_m\mathbf1$ on every background by polynomial continuation. Set

$$
 L=u^\dagger D_W(0)-(w+i\gamma_0s)u^\dagger.
$$

Left multiplication of the contact identity by $u^\dagger$, right multiplication by $u$, and the $i\gamma_0$ spin trace give

$$
 m_{\rm probe}=m+
 \frac{\operatorname{Re}\int dU\,e^{-S_W/g^2}h\,
      \operatorname{tr}_4(i\gamma_0 L P_{2,m}u)}{b}.
$$

The entire coincident contact before tracing is $V P_m\mathbf1_4$. Its projected trace is zero because $\operatorname{tr}_4\gamma_0=0$. All tree links still fluctuate in $L$. No Ward identity sets its expectation to zero away from flat fields.

For either traced two-source numerator, mass differentiation inserts $-\lambda^T C\lambda/2$ before the ordered source pair. Hence $G'$ uses the complete four-field coefficient, and $m_{\rm probe}'=s[(\operatorname{Re}\operatorname{tr}_4G')b-(\operatorname{Re}\operatorname{tr}_4G)b']/b^2$. Every derivative here acts on an unnormalized coefficient. The two-source and four-source integrals agree with their exactly blocked expressions by coefficientwise Berezin–Haar integration. In particular, blocking the four ordered rows keeps their three double contractions, every single contraction with its uncontracted pair and the four uncontracted rows, with their Wick permutation signs and the remaining coarse measure. The original two-source contact and every induced interaction survive the identity. [Full physical-source block, equations (6)–(9)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a25ea6491ecb34f4d2ba52b31e75d47cc308b63a/n1/research/stage30_20261124/wilson/exact_blocking.md)

## Every flat holonomy in the source support

Zero Wilson action means each plaquette equals one. All four fundamental holonomies commute. Each of them fixes $n$ under its adjoint action, so the transported neutral section is covariantly constant before the plane wave and spin seam are applied. Thus $T_i u=u$ for the three spatial shifts and $T_0 u=e^{ip}u$ everywhere, including the seam; $e^{ipN_t}=-1$. The corresponding inverse shifts have the conjugate eigenvalues. The four-spinor subspace reduces $D_W(m)$, and

$$
 D_W(m)u=u(m+w+i\gamma_0s),\quad L=0,\qquad
 u^\dagger P_{2,m}u=V P_m\frac{m+w-i\gamma_0s}{(m+w)^2+s^2}.
$$

The full $P_m$ is strictly positive on these flats throughout $|m|\le1/2592$. Indeed the commuting adjoint shifts admit joint phases $k_\mu$. A zero of the flat Wilson matrix requires each $\sin k_\mu=0$ and $m+\sum_{\mu\text{ directions}}(1-\cos k_\mu)=0$. In the stated interval this requires $m=0$ and all phases zero. The temporal adjoint holonomy would then have eigenvalue $-1$ to cancel the spin seam. This is excluded by $1/2\le z\le3/4$, since a fundamental eigenangle $\theta$ has $z=\cos^2\theta$ and adjoint eigenvalues $1,e^{2i\theta},e^{-2i\theta}$. The positive-mass orientation and continuity give the claim. The unweighted background value of the denominator is consequently

$$
 \operatorname{Re}\operatorname{tr}_4(i\gamma_0u^\dagger P_{2,m}u)
   =\frac{4V s P_m}{(m+w)^2+s^2}>0.
$$

By compactness its minimum over these flats and this closed mass interval is strictly positive. This also handles temporal doublers with $\sin k_0=0$ and $k_0=\pi$, for which the Wilson term contributes two.

## Large finite $\beta$ on the fixed lattice

For the estimates alone divide all *unnormalized* numerator and denominator integrals by $J=\int h e^{-S_W/g^2}dU$. This common factor is positive and independent of $m$. For any neighborhood of the flat set inside $\operatorname{supp}h$, its compact exterior has a positive minimum $d$ of $S_W$. An open set around a flat with $1/2<z<3/4$ has $h\ge c>0$, $S_W<d/2$ and positive Haar volume. Thus the exterior mass under $h e^{-S_W/g^2}dU/J$ is at most $C\exp[-d/(2g^2)]$. This argument needs no limiting distribution on the flat moduli.

Let $r=s\operatorname{Re}\operatorname{tr}_4G-(m+w)b$. Its background integrand with $h$ factored out and its first $m$-derivative both vanish on the flat set. All these integrands and the denominator integrand are continuous on the compact supported link space times the closed mass interval; complementary Pfaffian minors cover zeros at nonflat links. Hence for $g\to0$ on the fixed lattice,

$$
 \sup_{|m|\le1/2592}(|r|+|\partial_mr|)/J\longrightarrow0,
 \qquad \inf_{|m|\le1/2592} b/J\ge c_V>0,
 \qquad \sup_{|m|\le1/2592}|\partial_m b|/J\le C_V.
$$

The lower bound holds for sufficiently small $g>0$. Consequently $m_{\rm probe}=m+r/b$ tends to $m$ uniformly with its first derivative. Choose $\beta$ large enough that $|r/b|<1/5184$ and $|\partial_m(r/b)|<1/2$. The endpoint signs are opposite and $\partial_m m_{\rm probe}>1/2$ on the entire interval. This gives precisely one zero there. Compact integration against the analytic Wilson weight yields real-analytic dependence on $\beta$ and polynomial dependence of the two unnormalized traces on $m$. The implicit function theorem and uniqueness give a real-analytic zero on that half-line. Its absolute value is bounded by $\sup |r/b|$, which tends to zero.

The root lies in the signed transfer and fine-block domain. Its sign is undetermined, whereas the pointwise positive-Pfaffian current estimates were established for $0\le m\le1/2592$. The theorem gives neither a physical-volume-uniform coupling threshold nor a proof that this string-dressed condition removes the local scalar mass in the entire blocked source functional. These are outstanding B08 requirements.

## A fixed-lattice bound for the displacement of the zero

Let $A$ be the largest, over the finitely many tree-edge loops $W$ (tree path to an edge, that edge, then the reversed tree path from its endpoint), of the number of plaquettes in a chosen filling of $WHW^{-1}H^{-1}$. Such fillings exist because the fundamental group of the periodic cubical torus is abelian. Every filling expresses its boundary holonomy as a product of conjugates of plaquettes or their inverses. For the fundamental operator norm, $\|1-U_p\|^2=2-\operatorname{tr}_{\mathbf2}U_p\le S_W/2$. Telescoping along the filling gives

$$
 \|WHW^{-1}-H\|\le A\sqrt{S_W/2},\qquad
 \|\operatorname{Ad}(W)n-n\|_{\rm ad}\le 2A\sqrt{S_W/2}.
$$

For the second inequality, the adjoint norm of an anti-Hermitian traceless fundamental matrix is twice its operator norm, $\|H-H^{-1}\|_{\rm ad}=4|\sin\theta|\ge2$ on the support, and the inverse holonomy difference has the same norm as the forward difference. Each forward shift of $u$ therefore differs from its flat phase times $u$ by at most $2A\sqrt{VS_W/2}$ in operator norm. The inverse shifts obey the same bound by unitarity. The eight Wilson hopping projectors have norm one, so

$$
 \|L\|\le16A\sqrt{VS_W/2}.
$$

The complete minors $P_{2,m}$ and their mass derivatives have finite upper bounds on the compact gauge space times the closed signed mass interval. The contact formula therefore bounds $(|r|+|\partial_mr|)/J$ by a lattice-dependent constant times the mean of $\sqrt{S_W}$ under $h e^{-S_W/g^2}dU/J$.

For a flat field with $h>0$, take the product of fundamental link balls of operator radius $g$, for $0<g<g_V<1$. The Haar measure of each $SU(2)$ ball is bounded below by $c g^3$ by its smooth three-dimensional volume element. On the product $h$ stays bounded below, each plaquette differs from identity by at most $4g$, and $S_W\le192Vg^2$. There are $4V$ links. Hence $J\ge c_V' g^{12V}$. As $S_W\le48V$, split the mean at $S_W=(12V+1)g^2\log(1/g)$, obtaining

$$
 \frac{\int h e^{-S_W/g^2}\sqrt{S_W}\,dU}{J}
 \le g\sqrt{(12V+1)\log(1/g)}+C_V' g.
$$

Together with the proved lower bound on $b/J$ and upper bound on $|\partial_m b|/J$, this bounds $|m_{\rm probe}-m|+|\partial_m m_{\rm probe}-1|$ by $C_V''g(1+\sqrt{(12V+1)\log(1/g)})$ uniformly in the signed interval for sufficiently small $g$. The same upper bound applies to the magnitude of its unique zero. Neither the filling size, the Haar lower bound, nor the denominator estimate is uniform in $V$.
