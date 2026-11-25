# A half-plane resolvent bound in the pure Wilson law

Use the periodic pure Wilson gauge probability on any cubic torus of side $N$, $\beta=4\log N/K$ with $K>0$, and fix $0<b<b_{\rm pole}$, the [one-loop coefficient in stiffness units](critical_mass_dirac_maxwell_edge.md). Outside one gauge event of probability at most $N^4 C e^{-c\beta^2}$, the Wilson matrix with complex mass $m$ satisfies, simultaneously for every spin twist $z\in U(1)^4$,
$$
               \sup_{\operatorname{Re}m\ge-b/\beta}
                     \|(D_{0,z}+m)^{-1}\|\le C\beta.
$$
The matrix $D_{0,z}$ is the zero-mass fine Wilson operator with the unitary phase in each forward winding and its inverse in the reverse winding. This gives a root-free half-plane for the original mass Pfaffians at the sixteen real seams.

Choose $b<b_1<b_2$ strictly below the [constrained Maxwell coefficient](critical_mass_dirac_maxwell_edge.md) for fixed $\lambda>0$. For each of finitely many fixed real $\alpha$ apply the [shifted constrained Maxwell lower](wilson_mass_polynomial_pole_edge.md) to $W+\lambda(D_{0,z}-i\alpha/\sqrt\beta)^*(D_{0,z}-i\alpha/\sqrt\beta)$, where $W=\operatorname{Re}D_{0,z}$. Its intermediate target on mesoscopic boxes is $b_1/\beta$, its fixed-box lower target is $b_2/\beta$. The [single-box reflection argument](critical_mass_quenched_chessboard_review.md) applies without changing the shift: the spin lift for a geometric coordinate reflection is unitary and the squared norm retains the same $i\alpha$. The measured mark is a real gauge function. A flat unitary twist on any contractible box is removed by site phases. The fixed-box pressure estimate for each shifted mark is precisely the one in the cited complex-root proof. The Neumann heat argument for each low mesoscopic projection uses only domination of $W$ by the corresponding constrained form. Thus outside the indicated union of rare events every shifted form in this finite set is at least $b_1 I/\beta$ globally. The union over all origins already occurs in that argument and there is no union over twists.

Suppose a unit vector $u$ instead obeys $\|(D_{0,z}+m)u\|\le\eta/\beta$, with $\eta>0$ sufficiently small. Accretivity gives $-b/\beta\le\operatorname{Re}m\le\eta/\beta$ and $\langle u,Wu\rangle\le(b+\eta)/\beta$. The mass-zero operator is the sum of four terms $I-T$ with $T$ a unitary spin-projected directed shift for each axis. Cauchy–Schwarz over those four directions gives $\|D_{0,z}u\|^2\le8\langle u,Wu\rangle$. Consequently $\sqrt\beta\,|\operatorname{Im}m|\le\sqrt{8(b+\eta)}+\eta/\sqrt\beta$. Cover this fixed interval with finitely many centers $\alpha$ within $\varepsilon$ of $-\sqrt\beta\operatorname{Im}m$. Then
$$
 \|(D_{0,z}-i\alpha/\sqrt\beta)u\|
 \le \varepsilon/\sqrt\beta + (\eta+\max(b,\eta))/\beta .
$$
Taking $\eta,\varepsilon>0$ so that $b+\eta+\lambda\varepsilon^2<b_1$ contradicts the global lower for all large $N$. Finite dimensionality proves the claimed inverse estimate for the whole half-plane. Along the real interval the sign is fixed by the mass-positive orientation. The estimate controls the pure probability of exceptional fields. A pointwise pole on this small event still matters when integrating an unbounded inverse.
