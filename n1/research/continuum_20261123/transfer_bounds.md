# Exact bounds needed for a Majorana reweighting transfer

These are proved finite-measure statements and exact regulator identities. Their uniform hypotheses are stated explicitly. The uniform density hypothesis is a sufficient condition for transferring **bosonic marginal tightness**, not a necessary condition for constructing a quantum field theory and not a condition that supplies all fermion insertions. In fact, `admissibility_support.md` proves that global uniform density control relative to ordinary Wilson measure is impossible for this hard-cutoff regulator along the stated logarithmic-coupling sequences. This does not obstruct a direct construction of its continuum limit. Different ultraviolet gauge running is a further reason not to presume a global absolute-continuity relation between pure Yang–Mills and the gauge–gluino theory.

## 1. A quantitative transfer lemma

At each lattice spacing, let $\mu_a$ be a probability measure and let $P_a$ be a nonnegative measurable weight with $0<\int P_a\,d\mu_a<\infty$. For the compact regulator, $P_a$ includes its admissibility indicator, the oriented Majorana Pfaffian, and any difference in the gauge action relative to the reference measure. Define the normalized density and weighted measure by

$$
\rho_a=\frac{P_a}{\int P_a\,d\mu_a},\qquad d\nu_a=\rho_a\,d\mu_a.
$$

For any real $p>1$, Hölder's inequality gives, for every measurable event $E$,

$$
\nu_a(E)\le
\left(\int\rho_a^p\,d\mu_a\right)^{1/p}
\mu_a(E)^{1-1/p}.
\tag{1}
$$

Consequently, if the measures have been put on a common Polish space, if $\mu_a$ is tight, and if

$$
\sup_a\frac{\int P_a^p\,d\mu_a}
{\left(\int P_a\,d\mu_a\right)^p}\le M<\infty,
\tag{2}
$$

then $\nu_a$ is tight. For a requested tail bound $\eta>0$, take a compact set whose $\mu_a$-complement has measure at most

$$
\eta^{p/(p-1)}M^{-1/(p-1)}.
$$

Equation (1) then bounds every weighted tail by $\eta$. If $\mu_a$ and a subsequence of $\nu_a$ converge weakly, the limiting weighted measure is absolutely continuous relative to the limiting reference measure and its density has $L^p$ norm at most $M^{1/p}$. To prove this last claim, apply Hölder to bounded continuous functions, pass to the two weak limits, and extend the bounded functional to $L^{p/(p-1)}$; its dual density represents the weighted limit.

An observable version, not requiring an a priori common field space, is

$$
\int |O_a|^r\,d\nu_a\le
M^{1/p}
\left(\int |O_a|^{rp/(p-1)}\,d\mu_a\right)^{(p-1)/p},
\qquad r>0.
\tag{3}
$$

The pure-gauge public theorem is formulated as a correlation hierarchy. It must not silently be read as providing a probability measure on a chosen gauge-potential distribution space. Either that realization or the appropriate hierarchy estimates are additional inputs to using this lemma.

### An entropy alternative

For $H_a=\int\rho_a\log\rho_a\,d\mu_a$, conditional Jensen's inequality on an event and its complement gives

$$
H_a\ge
\nu_a(E)\log\frac{\nu_a(E)}{\mu_a(E)}
+[1-\nu_a(E)]\log\frac{1-\nu_a(E)}{1-\mu_a(E)}
\ge\nu_a(E)\log\frac1{\mu_a(E)}-\log2.
$$

Thus, for $0<\mu_a(E)<1$,

$$
\nu_a(E)\le\frac{H_a+\log2}{\log(1/\mu_a(E))}.
\tag{4}
$$

A uniform entropy bound is enough for tightness transfer. Positivity of each normalization is not such a bound.

## 2. An exact partition-function fluctuation criterion

Let $s_a=\mu_a(P_a>0)>0$. For $0\le t\le2$, define

$$
F_a(t)=\log\int_{P_a>0}P_a^t\,d\mu_a.
$$

The value at zero is $F_a(0)=\log s_a$, not zero when the weight vanishes on a positive-measure set. For $t>0$, let $\nu_{a,t}$ be the probability measure proportional to $P_a^t\,d\mu_a$. Wherever differentiation is justified by finite logarithmic moments,

$$
F_a'(t)=\int\log P_a\,d\nu_{a,t},\qquad
F_a''(t)=\operatorname{Var}_{\nu_{a,t}}(\log P_a).
$$

Twice applying the fundamental theorem of calculus yields the exact identity

$$
\begin{aligned}
\log\int\rho_a^2\,d\mu_a
&=F_a(2)-2F_a(1)\\
&=-\log s_a+
\int_0^2(1-|t-1|)
\operatorname{Var}_{\nu_{a,t}}(\log P_a)\,dt.
\end{aligned}
\tag{5}
$$

The integral formulation also has the corresponding extended-value convex interpretation. Therefore the following **specific** bounds would suffice at each fixed physical volume:

$$
\inf_a s_a\ge s>0,\qquad
\sup_a\int_0^2(1-|t-1|)
\operatorname{Var}_{\nu_{a,t}}(\log P_a)\,dt\le B<\infty.
$$

They give $M=e^B/s$ in (2) with $p=2$. The support term cannot be dropped in a massless theory with topological zero modes. These are reference-measure estimates; they still do not prove reflection positivity or supersymmetry. The hard-admissibility support obstruction shows that this particular sufficient route fails globally against ordinary Wilson measure even before the different matter contributions to gauge running are considered.

## 3. What the existing operator bound actually gives

Let the lattice contain $N$ sites. The adjoint four-component Majorana matrix $CD$ has size $12N$, with unitary $C$ and dimensionless $\|D\|\le2$. The determinant identity for the Pfaffian gives

$$
|\operatorname{Pf}(CD)|^2=|\det(CD)|\le2^{12N},
\qquad |\operatorname{Pf}(CD)|\le2^{6N}.
\tag{6}
$$

A coefficient after inserting $2r$ individual Grassmann variables is, up to its fixed Berezin sign, a principal Pfaffian minor. Its size is $12N-2r$, so the same argument gives the bound $2^{6N-r}$. Smearing and field renormalizations require their own factors.

For unchanged gauge action, the admissibility indicator cannot increase (6). Since $P_a^2\le2^{6N}P_a$, the available elementary estimate is only

$$
\int\rho_a^2\,d\mu_a\le
\frac{2^{6N}}{\int P_a\,d\mu_a}.
\tag{7}
$$

For a torus of side $L$, $N=(L/a)^4$. The repository establishes that the denominator is positive at each finite cutoff; it supplies no bound making (7) independent of $a$. This does **not** prove divergence of the actual second moment. It proves that finite-matrix norm control and positivity alone have not supplied the needed estimate.

### The overlap-kernel gap is not a gluino gap

On identity links, take an axis momentum $k=(2\pi/n,0,0,0)$ on an $n$-site periodic direction. At Wilson mass one the Hermitian Wilson kernel obeys exactly

$$
H(k)^2=1,
\qquad
D(k)^\dagger D(k)=4\sin^2(\pi/n)\,\mathbf1.
$$

The dimensionless singular value $2\sin(\pi/n)$ tends to zero, with

$$
\frac1{2\sin(\pi/n)}\ge\frac n{2\pi}.
$$

At zero momentum $D(0)=0$. The admissibility gap used to define the sign of $H$ therefore does not bound the inverse massless Dirac operator. Here $D$ is dimensionless, as in (6). The physical Dirac operator is $D/a$; at fixed $L=na$, the displayed nonzero-mode inverse lower bound in physical units is $L/(2\pi)$. The dimensionless divergence is not by itself an ultraviolet divergence of the physical inverse. The exact zero mode and the need to track scale factors remain.

## 4. Gluino insertions require additional measures

An even gluino insertion gives a signed or complex Pfaffian-minor density divided by the vacuum partition function. A bound on the vacuum density $\rho_a$ does not bound all such coefficient measures. In particular, on a background with four independent zero modes, the vacuum Grassmann integral is zero whereas the coefficient saturating those four modes equals the Pfaffian on the remaining variables and can be nonzero. This is exactly why taking the zero-mass limit of a product of the vacuum Pfaffian and inverse-Dirac contractions must precede discarding any zero sector.

For a smooth continuum SU(2) charge-one gauge background, the adjoint Weyl index is $2T(\mathrm{adj})=4$; hence four gluino insertions are the relevant saturation when these are the only zero modes. Here $T(\mathrm{adj})=2$ is the adjoint quadratic index in the normalization $T(\text{fundamental})=1/2$. Applying this integer multiple-of-four statement to every reconstructed lattice sector requires an SU(2) lift and the appropriate index/zero-mode isomorphism. Reality and Kramers degeneracy alone give evenness, not divisibility by four. No all-sector divisibility theorem is claimed here. The transfer problem needs estimates on the Pfaffian minors, including their cutoff scaling and contact extensions. Suzuki's lattice treatment of zero-mode cancellation is in equations (4.5)–(4.6): https://arxiv.org/html/hep-lat/0009036v4.

## 5. The hard admissibility boundary in a supersymmetry identity

For a fundamental SU(2) plaquette, its trace is real and its two eigenvalues are conjugate. Therefore

$$
(1-U(p))^\dagger(1-U(p))
=[2-\operatorname{tr}U(p)]\mathbf1,
$$

and the repository's condition is exactly

$$
\|1-U(p)\|<\varepsilon/2
\quad\Longleftrightarrow\quad
\operatorname{tr}U(p)-2+\varepsilon^2/4>0.
\tag{8}
$$

Write $\mathbf1_{\mathrm{adm}}$ for the product of the indicators in (8). For a differentiable lattice field variation $\delta_\epsilon$, distributional differentiation gives

$$
\begin{aligned}
\delta_\epsilon\mathbf1_{\mathrm{adm}}
={}&\sum_p
\delta_{\mathrm{Dirac}}\!\left(\operatorname{tr}U(p)-2+\varepsilon^2/4\right)
\delta_\epsilon\operatorname{tr}U(p)\\
&\hspace{5mm}\times
\prod_{q\ne p}
\mathbf1_{\operatorname{tr}U(q)-2+\varepsilon^2/4>0}.
\end{aligned}
\tag{9}
$$

Here $\delta_{\mathrm{Dirac}}$ is the one-variable Dirac distribution. This formula can equivalently be defined through smooth approximations of the indicator; it avoids choosing normals at intersections of faces.

In the unnormalized change-of-variables identity, (9) multiplies the insertion and the action weight. For an even insertion $O$, its explicit contribution to the normalized Ward identity is

$$
\frac{1}{Z_a}\int
 (\delta_\epsilon\mathbf1_{\mathrm{adm}})\,O\,e^{-S_a}
 \prod_{\text{links}}dU\,\mathcal D\lambda.
\tag{10}
$$

There is no such term for gauge transformations, since each plaquette trace is gauge invariant. A supersymmetry link variation does not in general preserve these traces. The ordinary Wilson factor is finite and nonzero at a regular admissibility face, so it does not remove (10). This is separate from the ordinary bulk supersymmetry breaking of the lattice action.

One may instead choose a local admissibility action whose weight vanishes at the boundary. That changes the regulator and contributes its own bulk variation; its equivalence to the target continuum theory still requires a bound. The present hard-boundary regulator needs (10) to vanish in the continuum Ward limit after all gluino integrations and renormalizations, not merely on smooth classical backgrounds.

## 6. The exact remaining Ward estimate

Assume that a continuum limit with the correct gauge and gluino Schwinger functions and positivity has first been constructed. The supersymmetry step still requires the renormalized finite-cutoff Ward identity, including its contact terms, to have a remainder tending to zero for every smooth compactly supported supersymmetry parameter and every separated gauge-invariant insertion. The remainder includes (10), the action defect, the measure divergence, and current counterterms. A uniform estimate such as an absolute bound by a fixed insertion-dependent constant times $a^\eta$, with $\eta>0$, would suffice. Suzuki's perturbative identity does not give that bound. No such bound has been established in this note.
