# The topological density of the original gluino connection

Use the original gluino connection $\nabla^0$ and the shifted connection $\nabla'$ in the native gauge action, in their common fundamental lift. Write $Q_0,Q'$ for their physical signed second Chern measures, normalized to total mass $q$ in the project's orientation, and $E'=\tfrac12|F_{\nabla'}|^2\,\mathrm d^4x$ for the shifted Yang–Mills energy measure. For every admissible fine field on the fixed physical torus of spacing $a$ and every real Lipschitz physical smearing function $f$,
$$
 \left|\int f\,\mathrm d(Q_0-Q')\right|
       \le C a\,{\rm Lip}(f)\, S_g,\qquad
 \|Q_0\|_{\rm TV}+\|Q'\|_{\rm TV}\le C S_g .                       \tag{1}
$$
The constants are uniform in all links, topological sectors and periods in fine units. Both native gauge actions qualify. For $q\ne0$ the deterministic signed comparison is consequently
$$
 \left|\int f\,\mathrm d\left(\frac{Q_0}{q}
                          -\frac{E'}{8\pi^2|q|}\right)\right|
 \le C a\,{\rm Lip}(f)\frac{S_g}{|q|}
       +\frac{\|f\|_\infty}{8\pi^2}\frac{S_g-8\pi^2|q|}{|q|}.        \tag{2}
$$

In unit-cell coordinates the shift is the adjoint-valued one-form $Y=\nabla^0-\nabla'=K_{\nabla^0}\mathrm d_{\nabla^0}^*F_{\nabla^0}$. The local stencil estimate for curvature and its derivatives, the $L^1$ norm of the convolution, and plaquette coercivity give
$$
 \|F_{\nabla^0}\|_2+\|F_{\nabla'}\|_2+\|Y\|_2\le C\sqrt{S_g},
 \qquad \|Y\|_\infty\le C .
$$
For example the bound on each local curvature derivative is a constant times the sum of the incident fine plaquette chords over a fixed stencil, so its squared integral summed across cells is bounded by $C S_g$. For the curvature of $\nabla'+tY$ the exact affine-curvature formula is $(1-t)F_{\nabla'}+tF_{\nabla^0}-t(1-t)Y\wedge Y$, also bounded in cell $L^2$ by $C\sqrt{S_g}$. The Chern–Weil transgression between the two connections is the exterior derivative of $-(4\pi^2)^{-1}\int_0^1{\rm tr}_{\bf 2}(Y\wedge F_{\nabla'+tY})\,\mathrm dt$ in the native $q=-(8\pi^2)^{-1}\int{\rm tr}_{\bf 2}(F\wedge F)$ convention. This globally defined three-form has unit-cell $L^1$ norm at most $C S_g$. Integration by parts brings down one cell derivative of the physical $f$, of norm at most $a\,{\rm Lip}(f)$. This proves (1), with total variation also bounded by the two curvature squares. The Hodge identity says $E'-8\pi^2\operatorname{sgn}(q)Q'$ is a nonnegative measure of mass at most $S_g-8\pi^2|q|$. This proves (2). [Original estimates for the shift and coercivity](../../../../plaquette_coercivity.md)

**Logarithmic physical trajectory.** In every actual positive conditional high-charge ensemble of the [self-duality theorem](sector_self_duality_force.md) on $g^2=K/\log N$, with $N^3/|q|\to0$ and the stated vanishing relative trial errors, the signed physical gluino Chern measure divided by $q$ is at bounded-Lipschitz distance tending to zero in every fixed positive moment from $E'/(8\pi^2|q|)$. Indeed the supremum in (2) over $\|f\|_\infty+{\rm Lip}(f)\le1$ is at most $C a S_g/|q|+(S_g-8\pi^2|q|)/(8\pi^2|q|)$. The source theorem bounds precisely these moments. The same implication applies directly in its exactly minimizing sectors whenever its own relative error tends to zero. In the logarithmic large charges $|q|/(N^4g^2)\to\infty$ the $N^3/|q|$ condition is automatic. The mass of the positive measure on the right tends to one. Thus all weak signed limit laws of the normalized gluino Chern density are supported on positive probability measures. Uniform approximation by Lipschitz functions and (1) extend the convergence of its comparison at any fixed continuous physical smearing. This statement concerns the original unshifted fermion connection at the actual physical running.

**Cold four-field law.** For the [physical chiral curvature large deviations](physical_chiral_curvature_deviations.md), replace $\mathcal C_k$ by the weak closure of the *pairs* of smooth energy and signed Chern measures of the same charge-$k$ connection. The identical upper bound and fixed smooth Haar trials prove the joint principle for $(E',Q')$ with rate $E'(T^4)-8\pi^2k$ on that closure and infinity outside. On bounded energy sets the signed measures have bounded total variation, which supplies weak compactness and uniform approximation of tests by Lipschitz functions. Equation (1) permits replacing $Q'$ by $Q_0$ in the joint principle. In detail the bounded-Lipschitz distance between them exceeds $d>0$ only if $S_g>d/(Ca)$. In the split upper bound of the curvature theorem retain half the action on this event and use the independent plaquette integral on the other half. Dividing by the positive insertion integral gives $\limsup g^2\log\mathbb P\{d_{\rm BL}(Q_0,Q')>d\}=-\infty$. The joint upper and lower bounds follow by fixed $d$ enlargements of closed sets and interior neighborhoods of open sets, then $d\downarrow0$; total-variation tails of the two signed measures follow from (1). Therefore at charge one the same one-point curvature result holds jointly for the actual gluino Chern density:
$$
   (E',Q_0)\quad\hbox{concentrates on}\quad
        \{(8\pi^2\delta_x,\delta_x):x\in T^4\}.
$$
For the common translation average the center is Haar uniform. With the exact sign reversal the charge-$(-1)$ pair is $(8\pi^2\delta_x,-\delta_x)$.

**Unshifted energy away from the center.** The unshifted Yang–Mills energy itself has no residual diffuse part on a charge-one sequence with $S_g\to8\pi^2$. To see this quantitatively use a real physical cutoff $0\le f\le1$ whose unit-cell Lipschitz constant is $h=a\,{\rm Lip}(f)$. Write $P$ for the actual skew plaquettes and $L_{s,U}$ for the original based filter (one of the terms in the four-corner action). The localized estimate at the fixed sufficiently small admissibility radius is
$$
 \|f P\|_2+\|f F_{\nabla^0}\|_2
 \le C\big(\|f F_{\nabla'}\|_2+\|f L_{s,U}P\|_2+h\|P\|_2\big).        \tag{3}
$$
Evaluate the scalar cutoff at sites for site fields and at continuum points for curvature. For a lattice shift word of length $r$ its commutator with $f$ costs at most $hr$, and for continuum straight transport the cost is at most $h|z|$. Applying the fixed-stencil Taylor argument of [plaquette coercivity, §§2–4](../../../../plaquette_coercivity.md) with $f$ on each output thus bounds the weighted curvature reproduction and its first two covariant derivative errors by
$$
 C\left(\varepsilon\|fP\|_2+
  \sum_{\mu\;\mathrm{lattice\ axes}}\|(T_\mu-1)(fP)\|_2+h\|P\|_2\right).
$$
Here $\varepsilon$ is the original fixed plaquette radius; each weighted Taylor remainder has an $O(\varepsilon)$ coefficient times a translated $fP$, and moving $f$ across the bounded stencil costs the last term. In the curvature shift formula moving $f$ to the differentiated curvature under convolution costs the same last term, since $K$ has absolute moments also after the translated-path curvature insertion. The commutator of the plaquette filter with $f$ has norm at most $Ch$ by its first absolute moment. The coercivity §1 quadratic estimate applied to $fP$ now bounds the displayed axis sum by
$$
 C\sqrt{\|fP\|_2(\|fL_{s,U}P\|_2+h\|P\|_2)}+C\sqrt\varepsilon\|fP\|_2 .
$$
Absorb the $\varepsilon,\sqrt\varepsilon$ terms at the original sufficiently small threshold and apply Young's inequality to the product. This gives the first norm in (3); the basic finite-stencil curvature estimate gives its second norm using $\|fP\|_2+h\|P\|_2$. No derivative of a rough gauge field was discarded.

On an action-minimizing sequence with shifted energy tending to $8\pi^2\delta_x$, the global filter norm tends to zero by the exact action identity. For $f$ supported off $x$, (3) gives $\|fF_{\nabla^0}\|_2\to0$. Thus each subsequential weak unshifted energy limit is $m\delta_x$ for some $8\pi^2\le m\le C$, the lower bound following from charge. Equation (1) fixes the signed topological mass at one even without an identification of $m$. This also gives joint concentration on that set of energy triples for the normalized cold insertions by the positive action-excess gap off every neighborhood.
