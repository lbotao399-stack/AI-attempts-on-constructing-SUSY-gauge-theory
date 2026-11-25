# The exact infrared logarithm for a fixed physical native source probe

Take either original fundamental-admissible action on a periodic four-torus of fixed physical side $\ell$, with $N\in3\mathbb N$ cells per direction, fine spacing $a=\ell/N$, $V=N^4$ sites and the original massless positively oriented Majorana. Fix a real smooth scalar test $f$ in a physical ball of radius below $\ell/4$, with nonzero integral, and a root in that ball. Let $F$ be the physical $L^2$ row obtained by multiplying by $f$, parallel transporting along the straight segments to that root in the original reconstructed connection, and integrating there. Keep all four spin and three adjoint color components. Thus $F$ has at most twelve complex rows, intertwines charge and chirality, and has squared Hilbert--Schmidt norm $12\|f\|_2^2$ at every cutoff and every gauge field. The root color and spin metric give a gauge-invariant complete source norm.

For $t>0$ use the [physical positive probe identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/research/stage30_20261124/infrared/full_source_mass_envelope.md): $Z(t,F)/Z_0$ is the gauge integral of the entire positive exterior norm divided by the *original physical vacuum*. Its numerator adds $tF^\dagger F$ in physical Dirac units. With $\beta=\ell^{-4}(\int f)^2$,
$$
 \boxed{\displaystyle
 \lim_{g\downarrow0}
 \frac{g^3}{\log(1/g)}\frac{Z(t,F)}{Z_0}
       =\frac{(\ell t\beta)^6}{2\sqrt{2\pi}}.}
 \tag{1}
$$
The limit holds at every fixed $N$ in the regulator's range and its coefficient is independent of $N$. Replacing $F$ by $F S_\mu$ for the [physical resolvent filter](physical_resolvent_source_comparison.md) gives the identical limit for every fixed $\mu>0$. The estimate supplies actual diagonal refinements with arbitrarily fast diverging normalized envelope; the order in (1) keeps $N$ fixed during $g\downarrow0$.

## Central-flat normalization of the whole source

At each of the sixteen central flat holonomies the adjoint connection is globally trivial in a parallel frame. A unit constant spin-color section has physical pointwise norm $\ell^{-2}$, so the compression of $F^\dagger F$ to its twelve-dimensional kernel is $\beta I$. The map $F$ from this kernel to the output is square and invertible. Inserting the physical mass in fine Dirac units multiplies it by $a$; the squared row scaling is exactly the reciprocal of the conversion from the cell Dirac to the physical Dirac. Let $\mathcal W_{\rm reg}(I)=\lim_{m\downarrow0}m^{-6}\mathcal W(\not D_f+m)$, with $m$ in the original fine-cell units. Then at the flat field the full perturbed weight is exactly
$$
 \mathcal W(\not D_f+a t F^\dagger F)=(a t\beta)^6\mathcal W_{\rm reg}(I).
 \tag{2}
$$
Unitary dilation in the row of (2) is understood. To check the normalization, split the twelve kernel directions from their complement in the original bordered polynomial. Saturating all twelve requires the top degree of the twelve output generators. The Pfaffian on the complement is its original primed value; no complementary propagator can enter this top monomial. The exterior norm in weight $t^{|I|}$ attaches factor $t^6$ to that monomial, and its determinant of the kernel row gives $(a\beta)^6$ in cell units. Equivalently, in the positive finite-rank determinant all off-kernel components of $F$ cancel in the Schur complement once its square kernel block is inverted. With the massless-site definition of $\mathcal W_{\rm reg}$ in the [physical vacuum asymptotic](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/weak_coupling_measure.md), the constant mode is mapped isometrically in flat cell units, so the two primed normalizations coincide. Every factor in (2) is strictly positive. The same argument applies to $F S_\mu$, because $S_\mu$ is exactly the identity on the kernel. At fixed $N$ both positive perturbed weights are bounded and continuous on the real admissible chart including this flat field, by the original finite bordered formula, the links' smooth reconstruction and the filtered resolvent identity. Global uniform-in-$N$ weight continuity is unnecessary for (1).

## The logarithm from the commuting normal integral

Use the [massless vacuum chart, §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/weak_coupling_measure.md) at a central orbit. Its variables are the twelve real Pauli entries of the constant potential $A$ and the $d=9(V-1)$ transverse mean-zero real variables $Y$. Denote the rooted Haar Jacobian at zero by $J_N$ and the Gaussian normal factor for $Y$ by $G_N=(2\pi)^{d/2}/\sqrt{\det H_g^\perp}$. The constant potential has leading action
$$
 \frac V2\sum_{\mu<\nu\;\mathrm{planes}}|A_\mu\mathbin{\times}A_\nu|^2 .
$$
Control the rank-one cone including its angular factor. Its smooth points have $A=x n^T$, $x\in\mathbb R^4$, $n\in S^2$, with the simultaneous sign counted twice. Put $r=|x|$. Use the highest singular pair to write
$$
 A=x n^T+Z,\qquad Z n=0,\quad x^T Z=0 .
$$
The normal matrix $Z$ has six Euclidean coordinates. At $Z=0$ the Jacobian is
$$
 \tfrac12 r^5\,dr\, d\Omega_3\,d\Omega_2\,d^6Z .
$$
Indeed the three tangents for $x/r$ and the two for $n$ each have length $r$ in the product metric; the radial and normal tangents have length one. The half accounts for the simultaneous sign. On $|Z|<c r$ the highest singular projections are smooth, and the Jacobian divided by this expression tends uniformly to one as $|Z|/r\to0$ by homogeneity and compactness of the two spheres. The product of the leading two singular-value squares gives $r^2 |Z|^2$ in the sum of squared commutators; its only other term is the product of the two normal singular-value squares. The difference between the full constant action and its displayed quartic has value and first normal derivative zero at $Z=0$: both are nonnegative and vanish there. Its second normal derivative is $O_N(r^3)$ on this cone by Taylor's formula for the degree-five-and-higher remainder. The derivative of the full action in $Y$ at $Y=0$ vanishes for each $A$ by translation symmetry. Its transverse Hessian tends to the given positive $H_g^\perp$.

The slice contribution outside compact neighborhoods of flat fields is exponentially small. On the regular flat set outside the central charts its $d+6$ nondegenerate normal directions cost $O_N(g^{d+6})$ since the positive test weight is bounded. Inside the central chart but outside $|Z|<cr$, the constant action bounds a positive multiple of $|A|^4$ on the angular directions in question, and the transverse action bounds $c_N|Y|^2$. That part is also $O_N(g^{d+6})$. Inside the cone $r<\sqrt g$ has the same bound by its twelve-dimensional volume. In $\sqrt g<r<r_0$ the full action is bounded below by $c_N(r^2|Z|^2+|Y|^2)$ upon choosing the fixed small chart. These estimates follow directly from the preceding Taylor bounds and remain true for the four-corner action, whose Hessian and leading constant quartic agree.

Now write $r=g^v$, $0<v<1/2$, $Z=gz/r$, $Y=gy$. With $r<r_0$ the unneeded infinitesimal interval at $v=0$ has vanishing measure in the limit. The normal Jacobians give $g^{d+6}dr/r$, and $|dr|/r=\log(1/g)dv$. For each fixed $0<v<1/2$, both $r$ and $g/r^2$ tend to zero. The preceding Taylor formula, the angular Jacobian and continuity of (2) give the pointwise limit
$$
 e^{-(y,H_g^\perp y)/2 -V|z|^2/2}\,
 J_N\,\mathcal W(\not D_f+a t F^\dagger F)_{\rm central}.
$$
The Gaussian lower bound on the action gives an integrable majorant in $z,y,v$ on that interval independent of $g$ at fixed $N$. Thus the unnormalized numerator from each central orbit, divided by $g^{d+6}\log(1/g)$, tends to
$$
 J_N G_N\,(a t\beta)^6\mathcal W_{\rm reg}(I)
 \underbrace{\tfrac14 |S^2||S^3|(2\pi/V)^3}_{16\pi^6 V^{-3}} .
$$
Here the second half is the length of the $v$ interval. The actual source-free vacuum coefficient at the same orbit, divided by $g^{d+9}$, is $J_NG_N\mathcal W_{\rm reg}(I)32\sqrt2\,\pi^{13/2}V^{-9/2}$ by the normalized reduced Majorana integral. Center seam signs leave every adjoint row, plaquette and scalar factor here unchanged. Dividing after summing the sixteen contributions cancels their actual common factors; $V^{3/2}a^6=\ell^6$ proves (1).

For any fixed $\varepsilon\in(0,1)$ and any sequence of eligible refinements $N\to\infty$ one can choose positive $g_N\downarrow0$ so that the quotient in (1) lies within relative error $\varepsilon$ at each cutoff. The two probes may be required simultaneously. The exact critical bare mass is zero throughout. This demonstrates the failure of a uniform C14 estimate over arbitrary sufficiently weak couplings even for twelve fixed smooth physical rows, with their true massless vacuum and all zero directions. A center-seam average gives exactly the same numbers. Noncentral boundary twists change the physical source functional. The argument does not estimate the source partition ratio on the particular logarithmic coupling trajectory, where the limits used to derive (1) cannot be interchanged.
