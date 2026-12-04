# Sharp block occupancy for positivity at the two bare mass endpoints

Wilson–Majorana B08/C14. Use the original couplings, compact gauge fields, one adjoint Majorana fermion, and antiperiodic temporal seam. Let $b=1/2592$. Start at mass $+b$, choose complete spacetime sites, and give each chosen site mass $-b$. Partition the period-$N$ torus into the October blocks of side three ($3\mid N$, $N\ge36$).

**Forty sites.** If every block contains at most 40 chosen sites, the real part of the Dirac operator is at least $(b/162)I$ on every gauge field. Its oriented Pfaffian is strictly positive. The locations inside different blocks can be chosen independently. This includes all subprofiles obtained by moving individual chosen masses anywhere in $[-b,b]$.

For a fine spinor take $f(x)$ to be the norm of its spin and colour vector at site $x$. Each Wilson edge energy dominates half the squared difference of the two endpoint norms, by unitarity of its parallel transport with the seam. Drop the nonnegative energies between blocks. The free three-site Neumann half-Laplacian has eigenvalues $0,1/2,3/2$. Its four-dimensional product block has constant unit ground vector $u$ and the same first positive eigenvalue $1/2$. [Wilson form and site-norm comparison](ward_sparse_static_masses.md)

On one block write $f=cu+g$ with $g$ orthogonal to $u$. The diagonal mass sign $S$ equals $-1$ on selected sites and $+1$ on the others. Then $\langle u,Su\rangle\ge(81-2\cdot40)/81=1/81$ and $\|S\|=1$. The real quadratic form on this block therefore satisfies
$$
\begin{aligned}
 \tfrac12\|g\|^2+b\langle f,Sf\rangle
 &\ge (b/81)|c|^2+(1/2-b)\|g\|^2-2b|c|\|g\|\\
 &\ge (b/162)|c|^2+(1/2-163b)\|g\|^2
 \ge (b/162)\|f\|^2 .
\end{aligned}
$$
The last coefficient of $\|g\|^2$ before the final bound is $1133/2592$. Increasing any mass preserves this lower bound. Along the interpolation from $+b$ the real oriented Pfaffian stays nonzero and keeps its positive reference sign. The inverse norm is at most $162/b$ uniformly in the cutoff, the gauge field and the pattern.

**Forty-one sites.** On every even admissible period, allowing 41 selected sites per block admits gauge fields of both Pfaffian signs at this same $b$. Choose every odd-parity site, where parity is that of the sum of the four coordinates. Each side-three block has 40 or 41 odd sites for every translate of the tiling. Each Wilson hop, including a thermal seam hop, joins opposite parities. For any constant masses $m_{\rm even},m_{\rm odd}>-4$ on the two parities put
$$
 4+m_* = \sqrt{(4+m_{\rm even})(4+m_{\rm odd})},\qquad
 G_{\rm even}^2=\frac{4+m_{\rm even}}{4+m_*},\qquad
 G_{\rm odd}^2=\frac{4+m_{\rm odd}}{4+m_*}.
$$
The site-diagonal matrix $G$ has these positive square roots as entries, $G_{\rm even}G_{\rm odd}=1$ and $\det G=1$ because the two sublattices have equal size. Thus all hops and their signs agree in
$$
 CD_{m_{\rm even},m_{\rm odd}}=G^T CD_{m_*}G,\qquad
 p_{m_{\rm even},m_{\rm odd}}=p_{m_*},\qquad
 I_{m_{\rm even},m_{\rm odd}}(F)=I_{m_*}(FG^{-1}) .
$$
Here $I(F)$ is the undivided Gaussian integral of the ordered rows of $F$. The last equality is the Berezin change of variables and includes every coincident source. For $m_{\rm even}=b$, $m_{\rm odd}=-b$ the uniform comparison mass satisfies
$$
 0<-m_* =\frac{b^2}{4+\sqrt{16-b^2}}<\frac15 .
$$
The [two-layer Wilson witnesses](negative_pfaffian_probability.md) at this strictly negative mass supply both signs on open sets at every such $N$. The vacuum equality transfers them to the checkerboard field by field, with the original gauge weight. More generally the product $(4+m_{\rm even})(4+m_{\rm odd})$ determines an exact sign boundary. Above $16$ the homogeneous comparison mass is positive. At $16$ it is zero and the Pfaffian is nonnegative by mass continuation. A flat holonomy cancelling the antiperiodic seam on a charged colour plane attains a zero, whereas the identity thermal field has no zero temporal momentum and has a positive Pfaffian. For products from $361/25$ inclusive up to $16$ exclusive the cited two-layer fields realize both signs. Thus $m_{\rm even}=4b/(4-b)$ exactly compensates $m_{\rm odd}=-b$ to the mass-zero gauge law.

In particular the 40-site integer threshold is sharp at period 48. At that period the positive class allows $40\cdot16^4=2621440$ selected spacetime sites.

**The prescribed homogeneous mass.** To reproduce $m_*=-b$ itself while keeping $+b$ on every even site, the required odd-site mass is
$$
 m_{\rm odd}=\frac{(4-b)^2}{4+b}-4=-\frac{b(12-b)}{4+b}
 =-\frac{31103}{26876448}.
$$
Use the rows $FG$ on the two-sublattice regulator to obtain the original homogeneous rows $F$ at $-b$. Apply this replacement to every term of each Ward reading on each of its two independent histories. Both the gauge-integrated row and its original partition normalization then agree exactly. This representation concentrates the entire physical mass change on half the sites; the mass on those sites lies below $-b$. For the original two-gluino clover readings one can retain the original unscaled row operators. Average their undivided values under both assignments of the two masses to the sublattices on the same field. The vacuum weight agrees exactly. For insertions at $x,y$, their average is the homogeneous row times one for opposite site parities and times $(G_{\rm even}^{2}+G_{\rm even}^{-2})/2$ for equal parities. The gauge clovers do not change. For the rational mass pair just derived, the inverse equal-parity factor is
$$
 \frac{2(4-b)(4+b)}{(4+b)^2+(4-b)^2}=\frac{16-b^2}{16+b^2}.
$$
Write $C(t,\mathbf p)$ for the spatial Fourier sum at time displacement $t$ of the averaged, unscaled checkerboard row and $C_{-b}$ for the homogeneous row in the same units. The equal-parity indicator is $[1+(-1)^{t+\Delta x_1+\Delta x_2+\Delta x_3}]/2$, with $\Delta x_i$ the spatial displacement of the gluinos. Hence the full zero-spatial-momentum reading on the physical mass is
$$
 C_{-b}(t,\mathbf0)=
 \frac{107495424}{107495425} C(t,\mathbf0)
 -\frac{(-1)^t}{107495425} C(t,(\pi,\pi,\pi)).
$$
Apply this identity at each time before forming the centered differences, and on each history before forming the Ward determinant. Alternatively, at the level of the gauge integral a one-site translation exchanges the two assignments when the source origins are averaged with the original seam convention. The formula with both assignments holds fieldwise. Although the coefficient of the staggered reading is small, the sign of the determinant still requires both original independent-history contributions on the physical scale.

Li Botao, human operator. OpenAI Codex, calculation on [input 9e0cfcd3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9e0cfcd31d983b2ff6c3397f2b5763118fad8ac7). Internal OpenAI Codex reviewer `scope_review` supplied the block estimate and checked the orientation, finite-period sign witnesses and source transformation. [Exact block, mass and source checks](check_ward_block_mass_sign.py) · [Positive reference and local signed Pfaffian](ward_mass_flip_overlap.md) · [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107)
