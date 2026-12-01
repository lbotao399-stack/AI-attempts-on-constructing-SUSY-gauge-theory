# What bare mass tuning can change in the free supercharge test

Use the quadratic Wilson transfer about the trivial flat background in infinite Euclidean time, with dimensionless energy and periodic spatial momenta. Write $q=\sum_{i\,\mathrm{spatial\ axes}}\widehat k_i^2$, $\widehat k_i=2\sin(k_i/2)$, and $m$ for the dimensionless canonical Wilson mass. Let $E_b$ denote the energy of a transverse gauge mode and $E_f$ the energy of the Wilson gluino at the same nonzero momentum. The two free transfer poles obey
$$
 2(\cosh E_b-1)=q,\qquad
 \cosh E_f-\cosh E_b=
 \frac{m^2-(q^2+\sum_{i\,\mathrm{spatial\ axes}}\widehat k_i^4)/4}
      {2(1+m+q/2)} .
 \tag{57}
$$
Indeed the positive gluino pole satisfies
$$
 \sinh^2 E_f=\sum_{i\,\mathrm{spatial\ axes}}\sin^2 k_i+
       (1+m+q/2-\cosh E_f)^2 .
$$
Cancel the two squared hyperbolic cosines and use $\sin^2 k_i=\widehat k_i^2-\widehat k_i^4/4$. This gives (57) for either allowed mass sign. The earlier [compact Ward-root calculation, (2)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/41bcb5fb6e2d0d1bd3d41528131bc1309b7949ac) uses the same quartic splitting in its massless expansion; the splitting must also be retained when testing the improved generator.

A scalar adjustment to the spatial mass symbol, leaving the original temporal hopping and vector derivative unchanged, substitutes $m=d(k)$ in (57). Suppose it is real, cubic-invariant, even and smooth near zero with $d(0)=0$. Write $b$ for its coefficient at order $q$, equivalently $d(k)=bq+O(q^2)$. For a Euclidean unit vector $p$ and $k=t p$, direct division using $\sinh(E)/t\to1$ uniformly between the two poles gives
$$
 \lim_{t\downarrow0}\frac{E_f(tp)-E_b(tp)}{t^3}
 =\frac12\left[b^2-\frac{1+\sum_{i\,\mathrm{spatial\ axes}}p_i^4}{4}\right].
$$
The quartic angular coefficient ranges from $1/3$ on a body diagonal to $1/2$ on an axis. Hence
$$
 \min_{b\in\mathbb R}\max_{|p|=1}
 \left|\lim_{t\downarrow0}\frac{E_f(tp)-E_b(tp)}{t^3}\right|
 =\frac1{24},\qquad b^2=\frac5{12}.
 \tag{58}
$$
For the actual massless action $b=0$ and the axial coefficient is $-1/4$. This concerns a dispersion error of order $a^2$ in physical energy at fixed physical momentum. The minimization even allows a momentum-dependent scalar improvement. A common constant mass preserving the massless pole at $k=0$ gives $m=0$ in the free action.

**Color-singlet source test.** Take $k$ on spatial axis one with $0<|k|<\pi$. Contract two original spatial clovers $F_{12}(x),F_{12}(y)$ with one spatial parallel transport from $x$ to $y$ and its inverse inside the fundamental trace, fixing any spatial path for each pair. Sum with Fourier weights selecting $k,-k$, divide by $g^2$ and subtract the vacuum scalar. This defines a gauge-invariant source before the quadratic expansion. To leading order each $F_{12}/g$ has the transverse Fourier row $i\sin k_1\, A_2(k)$ when $A_2$ denotes the canonically scaled linearized link potential. The transporter is the identity at this order. The source thus creates a two-gluon color singlet of energy $2E_b$ in the quadratic nonzero-momentum sector.

For both the original and improved odd variations the link transformation is the same. On this axial mode its endpoint average in direction two is one. Varying the two transverse gauge rows of the singlet creates a gluon and a gluino with the opposite momenta, summed with the original invariant color contraction. The two possible assignments are orthogonal. Varying the parallel transport starts at higher order in $g$. For a nonzero numerical polarization the two spin residues together have positive weight: after the spin reflection, their sum is a strictly positive scalar multiple of $\sinh E_f\,I+(1+m+q/2-\cosh E_f)\gamma_0$ up to the harmless spinor-basis conjugation. Its smaller eigenvalue is strictly positive by the pole equation and $\sin^2 k_1>0$. The energy in this odd source is $E_f+E_b$. At the actual $m=0$ it differs from $2E_b$ for each such axial momentum. Equation (56) improves the time-vector square on a gauge solution, while (57)–(58) test conservation on propagating bosonic and fermionic states. The nonperturbative critical mass and the joint interacting low-energy Ward limit still require control of the normalized measure.

[Compact thermal source theorem (59)–(64)](thermal_pole_filter.md) · [Independent pole and source audit](ghost_poles_review.md) · [Finite checks](verify_time_ghost.py)
