# Wilson free poles in a gauge-singlet test of the spinor variation

**Independent review by OpenAI Codex.** This calculation uses the original Wilson quadratic action about the identity flat connection and infinite Euclidean time. Fixed nonzero spatial modes on a periodic box suffice. It is an exact free-transfer statement for transverse gauge modes and one Wilson–Majorana gluino. The interacting compact ground state and the other flat connections are not inputs to its residue.

## Exact energy difference and optimal cubic scalar adjustment

For spatial momentum $k$, put $\widehat k_i=2\sin(k_i/2)$ and $q=\sum_i\widehat k_i^2$, with the sum over the three spatial directions. The Wilson transverse-gluon pole in lattice units obeys $\cosh E_g=1+q/2$. For a real momentum-dependent scalar mass $d(k)$ in the Wilson operator, keep its original vector part, spatial Wilson term $q/2$ and temporal Wilson hopping. Then $b_W=1+d(k)+q/2$ and
$$
 2b_W\cosh E_f=b_W^2+1+\sum_i\sin^2 k_i .
$$
We use $b_W>0$, automatic at sufficiently small $k$ for a gapless analytic adjustment $d(k)=O(q)$. Subtract the bosonic pole and use $\sum_i\sin^2k_i=q-\sum_i\widehat k_i^4/4$. This gives exactly
$$
 \cosh E_f-\cosh E_g
 =\frac{d(k)^2-(q^2+\sum_i\widehat k_i^4)/4}
             {2(1+d(k)+q/2)}.
$$
A real cubic-invariant quadratic term is $d(k)=bq+O(q^2)$. For a unit spatial direction $p$ and $k=rp$, $E_f/r$ and $E_g/r$ tend to one as $r\downarrow0$. Dividing the cosh difference by its mean-value $\sinh$ factor gives the uniform directional coefficient
$$
 \lim_{r\downarrow0}\frac{E_f(rp)-E_g(rp)}{r^3}
 =\frac12\left[b^2-\frac{1+\sum_i p_i^4}{4}\right].
$$
Here $1/3\le\sum_i p_i^4\le1$ with equality at a body diagonal and an axis, respectively. The optimum over real $b$ is therefore
$$
 \min_b\max_{|p|=1}\left|
  \lim_{r\downarrow0}\frac{E_f(rp)-E_g(rp)}{r^3}\right|
 =\frac12\cdot\frac{1/2-1/3}{2}=\frac1{24},
 \qquad b^2=\frac{5}{12}.
$$
At the original gapless Wilson mass, $d=0$, the axial coefficient is $-1/4$. At the minimax value it is $-1/24$. With $k=a p_{\rm phys}$ and energies divided by the common spacing $a$, these are coefficients of $a^2|p_{\rm phys}|^3$. A constant bare mass change and an irrelevant momentum-dependent scalar term are distinct modifications. The minimax result does not force an axial mismatch for every adjustment: $d(k)=q/\sqrt2$ matches *all* axial poles exactly, while failing in other directions.

## A compact gauge-invariant representative

Choose one time slice and, for every site pair $x,y$, a prescribed spatial path with parallel transporter $U_{xy}$. Take the reverse path for the reversed pair. Let $F_{12}$ be the original spatial four-leaf clover and consider
$$
  -\frac{2}{g^2 N^3}\sum_{x,y\,\mathrm{spatial\ sites}}
 e^{-ik\cdot(x-y)}\operatorname{tr}_{\bf2}
 [F_{12}(x)U_{xy}F_{12}(y)U_{xy}^{-1}] .
$$
Every summand is exactly invariant under compact local gauge transformations. Its leading quadratic coefficient, for spatial Fourier fields normalized with $N^{-3/2}$, is the contraction of the two linearized $F_{12}/g$ modes at $k,-k$ over all three adjoint colors. Subtract its scalar free-vacuum expectation to form the centered two-gluon test $O_k$. The mode projection is spatially extended and this subtraction does not affect its variation.

Take $k=(k_1,0,0)$, $0<|k_1|<\pi$ on the spatial momentum grid. The curl contribution from the direction-one gauge field vanishes and the four-leaf clover on the transverse field has factor $[(e^{ik_1}-1)+(1-e^{-ik_1})]/2=i\sin k_1$. Thus the leading operator is
$$
 O_k=\sin^2 k_1\sum_{j\,\mathrm{adjoint\ colors}}:A_2^j(k)A_2^j(-k): .
$$
Here normal ordering denotes exactly the free-vacuum subtraction for this quadratic operator. Its vacuum-created transverse singlet has energy $2E_g(k)$. The original link variation (15) and the proposed changed-gluino variation have the same action on this gauge polynomial. On a direction-two gauge link the endpoint gluino average has Fourier factor $(1+e^{ik_2})/2=1$, so the leading variation is
$$
 Q_\xi O_k=\sin^2k_1\sum_{j\,\mathrm{adjoint\ colors}}
 \big[(\lambda^j(k)^TC\gamma_2\xi)A_2^j(-k)
       +A_2^j(k)(\lambda^j(-k)^TC\gamma_2\xi)\big].
$$
The transported tensor in the exact operator is $I+O(g)$ around the identity, and applying the link variation to it supplies an additional factor $g$: its variation makes no contribution to this leading two-particle expression. The two assignments of nonzero gluon momentum are orthogonal since $k\ne-k$ on the chosen grid. The resulting state is again a color singlet.

## Residues and energy support

For positive integer temporal separation the free transverse propagator at fixed $k$ is $e^{-tE_g}/(2\sinh E_g)$. In the original Wilson spinor convention the separated inverse has numerator $(b_W-\cosh E_f)I+\gamma_0\sinh E_f-i\gamma_1\sin k_1$. For positive-time canonical spinor pairings multiplying on the right by $\gamma_0$ gives, after extraction of the time exponential, the positive matrix
$$
 \frac{I\sinh E_f+(b_W-\cosh E_f)\gamma_0-i\gamma_1\gamma_0\sin k_1}
      {2b_W\sinh E_f}.
$$
This follows directly by the temporal Fourier contour: the denominator is $2b_W(\cosh E_f-\cos k_0)$ with the pole at $k_0=iE_f$, and the canonical adjoint gives the displayed spin reflection. Transposing or using the other Majorana row convention conjugates the residues by the fixed spin identification or changes the sign of the momentum term; neither affects the argument. The Hermitian Clifford matrices $\gamma_0,-i\gamma_1\gamma_0$ anticommute and square to $I$. The pole equation gives
$$
 \sinh^2E_f=(b_W-\cosh E_f)^2+\sin^2k_1.
$$
Each residue is nonnegative, and the sum at $k,-k$ has least eigenvalue $(\sinh E_f-|b_W-\cosh E_f|)/(b_W\sinh E_f)>0$. Thus the two different gluon momenta in $Q_\xi O_k$ have a strictly positive combined squared norm for *every* nonzero $\xi$, since $C\gamma_2$ is invertible. Wick contraction over the color singlet leaves the positive factor three. The centered bosonic reflected correlation has a nonzero coefficient of $e^{-2tE_g}$, and the reflected odd correlation has a nonzero coefficient of $e^{-t(E_f+E_g)}$; there is no other energy in either leading vacuum-created vector. These are ordinary free physical transfer exponents with the longitudinal modes absent and with no thermal wrap or coincident-time contact.

In particular, at $d=0$ the two singlet energies differ at every nonzero axial $0<|k_1|<\pi$, and their difference divided by $|k_1|^3$ tends to $-1/4$. At the minimax adjustment they differ for all sufficiently small nonzero axial momenta by the nonzero directional coefficient. In a time-translation-commuting unbroken symmetry representation annihilating the free vacuum the variation of an eigenstate-creating operator would create a state at the same energy. This singlet test excludes that identification for the given axial splitting. Changing the current, or changing only $Q_\xi\lambda$, cannot alter either quadratic propagator or the displayed variation of a purely bosonic test. This does not exclude restoration in the continuum, or a change of the actual lattice kinetic action outside the scalar class examined above.

The earlier repository item [#78](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/78) is an issue. Its corresponding [pull request #81](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/81) studies roots of compact two-projection current Ward conditions and a separate running-coupling visibility bound. The local [earlier free-pole calculation](../wilson_compact_ward_root/ward_review.md) supplies the same two quadratic dispersion equations. A zero of its thermal current projection gives neither equality of these mode energies nor an interacting mass or supersymmetry theorem for the present test.
