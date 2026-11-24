# A local zero-mass condition for the native Majorana source

Use the original or four-corner compact gauge action, trivial external center background, periodic spinors, zero component angles, and the positive-mass orientation. Work in fine-cell units on a torus with each period at least four, at a finite coupling for which the massless partition is positive. At a site $i$, let $B_i$ be the physical spin-independent adjoint average with the original radial transport and real weight $\rho_i$. In the original massive integral add $sB_i^\dagger B_i$ to the Dirac operator $\not D+m$, with the same heat subtractions. The local observable is the logarithmic derivative of this integral with respect to $s$ at zero. The derivative keeps the Majorana factor $1/2$. The source is gauge invariant because a vertex gauge transformation acts orthogonally on the target of $B_i$.

For every real $0<|m|\le1$ that derivative divided by $m$ satisfies

$$
\frac{6\|\rho_i\|_2^4}
{(\|\nabla\rho_i\|_2+\tfrac{39}{4}F_0\|\rho_i\|_2)^2+m^2\|\rho_i\|_2^2}
\ \le\ \frac1{2m}\left\langle\operatorname{Tr} B_i(\not D+m)^{-1}B_i^\dagger\right\rangle_{g,m}
\ \le\ \frac{6\|\rho_i\|_2^2}{m^2}.
$$

Here the trace is over the twelve complex spin and adjoint color components, and the expectation uses the full source-free interacting gauge probability at the indicated mass. In the lower bound $F_0$ is the regulator's common upper bound on the six adjoint curvature norms. Thus the local insertion has the sign of $m$. At fixed cutoff it is analytic at zero, its only zero on this interval together with the origin is $m=0$, and its derivative there is at least the left side evaluated at $m=0$.

**Proof.** The anti-Hermitian $\not D$ anticommutes with chirality $\gamma_5$. The inverse identity and spin-independent smearing give the exact trace

$$
\begin{aligned}
(\not D+m)^{-1}&=(m-\not D)(\not D^\dagger\not D+m^2)^{-1},\\
\operatorname{Tr}B_i(\not D+m)^{-1}B_i^\dagger
&=m\operatorname{Tr}B_i(\not D^\dagger\not D+m^2)^{-1}B_i^\dagger.
\end{aligned}
$$

Conjugation by $\gamma_5$ reverses the trace of the term containing $\not D$. The finite-rank Majorana variation gives the stated half-trace, including at gauge fields with massless zero modes when $m\ne0$. In the trivial center background the adjoint index is $4q$ for integral charge $q$, and quaternionic pairing gives an even kernel mass power. Thus the signed heat weight at $-m$ equals the positive weight at $m$ field by field. [Finite-rank variation and orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/fermion_refinement.md) · [Mass sign on all sectors](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/center_axial_response.md)

For a unit spin-color vector $v$ at $i$, the radial frame makes $B_i^\dagger v=\rho_i v$ on its support. Its covering cube has side $13/4$, smaller than each period. Consequently $\|B_i^\dagger v\|=\|\rho_i\|_2$. For each of the four coordinate components the radial potential has norm at most $39F_0/16$. The Euclidean Clifford relations give $\|(\gamma\cdot\partial\rho_i)v\|_2=\|\nabla\rho_i\|_2$. Hence

$$
\|\not D B_i^\dagger v\|_2\le\|\nabla\rho_i\|_2+\tfrac{39}{4}F_0\|\rho_i\|_2.
$$

Apply Cauchy–Schwarz to $(\not D^\dagger\not D+m^2)^{1/2}B_i^\dagger v$ and $(\not D^\dagger\not D+m^2)^{-1/2}B_i^\dagger v$. Their inner product is $\|\rho_i\|_2^2$. The upper bound uses $(\not D^\dagger\not D+m^2)^{-1}\le m^{-2}$. Trace these form bounds over an orthonormal basis, take the Majorana half and integrate. Each bound is independent of the physical volume and the bare coupling. [Radial frame and curvature bound, §§2–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/flat_background_block.md)

At zero mass, two physical fields cannot saturate a nonempty kernel. The integral adjoint index and quaternionic chiral pairing give at least four complex zero modes when there are any. At an invertible field the chiral diagonal trace is zero. The bordered Pfaffian continuation and the bounded holomorphic heat lift on a fixed mass disk permit Haar integration coefficient by coefficient. Positivity of the finite massless partition permits division near zero. The resulting function of $m$ is odd and analytic there. Dividing by $m$ and taking the limit gives the stated strictly positive slope, including all possible saturated contributions to that slope. [Original ordered sources and holomorphic mass continuation, §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/gluino_source_mass_endpoint.md)

The site insertion may be carried as an external physical source through any allowed number of exact native block integrations. Source transport gives the same number because Berezin integration over each normalized auxiliary block preserves the original polynomial with external sources, including its higher fermion coefficients. The estimate concerns this original one-cell insertion. Its identification with the soft quadratic coefficient of the complete renormalized local action is open. On the cubic periodic torus at the identity coarse links of the three-to-one block of §4 below, the complete contact-removed two-point matrix annihilates the constant spinors, so amputation by its inverse there is undefined. The raw coarse logarithm also has a positive scalar quadratic coefficient on these spinors at small nonzero coupling. [Physical block identity, quartic contribution and constant modes, §§3–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/physical_gluino_block.md)
