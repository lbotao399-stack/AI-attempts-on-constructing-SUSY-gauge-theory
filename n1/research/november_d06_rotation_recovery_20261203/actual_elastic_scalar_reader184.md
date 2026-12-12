# R184: actual elastic transfer mass of a Wilson scalar reader

D06 / Issue #300, evidence PR #303; original AP/P Wilson–Majorana,
human operator Renko6626, native ChatGPT Astra. Input PR head
b65b5345a18a4e8212a2557bfb4337aa76873c39, observed main
4054ddf993dc4f64fbb61862113b0a1877ed64b1, frozen D06 acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2. Does not prove or disprove
closure of the physical \(D_\beta/J_\beta\) mixed source channel.

**Result.** Fix a finite cubic spatial torus of side \(L>6\),
isotropic Wilson \(\beta>0\), real \(m>-1\), and AP Euclidean
time period \(N>6\). For the actual local scalar
\(F=\operatorname{Tr}_{Ad}Q_{0j}\) on a one-gap temporal face,
there exists a longer AP time period \(N+h\), with **identical**
spatial box, \(\beta\), and \(m\), for which its original signed
normalized mean changes. In particular its centered fixed-strip
*reflected square* has nonzero elastic mass, at exact transfer
log ratio zero, for **every** such real \(m\). The same result
holds for the literal local polynomial mass reader
\(F_x=\partial_{m_x}\operatorname{Tr}H^6\) whenever its two padded
strips fit. The period \(h\) may depend on the parameters and
reader. A generic-m result for a broader fixed-degree class is
recorded separately in §4. This rules out universal exact
elastic deletion by ordinary centering even in the real signed
Wilson model. It is not a uniform lower bound on a mass trajectory
and does not establish an elastic part in the full mixed response.

## 1. Exact period-reweighting diagnostic on the original physical transfer

Use the [original canonical signed AP/P transfer][transfer], §§5–6,
and [rectangular pressure][rect], §§1–2. Fix the *spatial*
regulator, \(\beta,m\), and one even original gauge-invariant
width-\(s\) insertion \(U\); do not change its physical shape as
the time period varies. For the local mass polynomial, the mass
parameters are held fixed during this change of period. Marking
a temporal adjoint plaquette simply marks one crossing gauge
convolution with its same class function, keeping all fermionic
placements. Bounded finite-word intervals with even spin
continuation have the same insertion \(U\) at each period as the
seam is placed outside the strip. Let \(T\) be the positive
trace-class neutral transfer at these fixed parameters, and use
the exact ordinary AP trace \(\mathfrak Z_N=\operatorname{Tr}T^N\).
This is not a Pfaffian modulus or the trace with fermion parity.
The transfer can be taken injective for ordinary \(\beta>0\) and
\(m>-1\); the Wilson link coefficients are strictly positive and
the bounded complete spatial factors are injective.

Let distinct positive \(\lambda\) run through eigenvalues of \(T\),
with finite rank projector \(P_\lambda\), rank \(d_\lambda\), and
\(\mu_N=\operatorname{Tr}(T^{N-s}U)/\mathfrak Z_N\).
For \(N\) large enough for two padded strips, define the
normalized elastic square and its energy-scalar part
\[
 \begin{split}
 B_\lambda&=\lambda^{-s}P_\lambda U P_\lambda-\mu_N P_\lambda,\qquad
 b_\lambda=d_\lambda^{-1}\operatorname{Tr}B_\lambda,\\
 M_0(N,U)&=\sum_\lambda \frac{\lambda^N}{\mathfrak Z_N}
                         \|B_\lambda\|_{\rm HS}^2,\qquad
 M_{\rm cen}(N,U)=\sum_\lambda p_\lambda |b_\lambda|^2,\quad
 p_\lambda=d_\lambda\lambda^N/\mathfrak Z_N .
 \end{split}                                                       \tag{1}
\]
In the R183 convention the weight is \(\lambda^{N-2s}\)
on the centered unnormalized strip; (1) is precisely the same
zero-log-gap mass, including *all* pairs in a degenerate block.
The difference \(M_0-M_{\rm cen}\) is the nonnegative weighted
sum of the squared traceless parts within those blocks. Neither
part is automatically removed by ordinary centering.
All sums of squares here are finite by the reflected endpoint
bound for a fixed bounded ordered insertion in [#528][two]
(or \(\operatorname{Tr}T^{N-2s}<\infty\) at the larger periods).

For \(h\ge0\) an integer, put
\(w_h(\lambda)=\lambda^h/\mathbb E_{p}\lambda^h\).
Then \(\mu_{N+h}-\mu_N=\mathbb E_p[(w_h-1)b_\lambda]\),
so Cauchy–Schwarz gives
\[
 |\mu_{N+h}-\mu_N|^2\le
 M_{\rm cen}\left(\frac{\mathfrak Z_N\mathfrak Z_{N+2h}}
                       {\mathfrak Z_{N+h}^2}-1\right)\le
 M_0\left(\frac{\mathfrak Z_N\mathfrak Z_{N+2h}}
                       {\mathfrak Z_{N+h}^2}-1\right).              \tag{2}
\]
This is invariant under rescaling the single-slice transfer by
a fixed positive constant. An analogous finite linear combination
of the \(w_h-1\) gives a diagnostic for \(M_{\rm cen}\). In fact
the supremum of the squared centered linear-functional value
divided by the variance of such a real linear combination equals
\(M_{\rm cen}\) for a real selfadjoint gauge insertion: polynomials
are dense in \(L^2(p)\) on the compact spectral interval and
centering removes just the constant. In particular
\(M_{\rm cen}=0\) iff \(\mu_{N+h}\) is constant for all \(h\ge0\).
This equivalence for the energy-scalar part does not remove its
traceless equal-energy neighbors. No derivative of the spatial
period or of the mass is used in (2).

## 2. Direct original signed Wilson–Majorana temperature response

Use the original canonical transfer [§§5–6][transfer], in its
crossing cut \(T=B^{1/2}(K\otimes 1_{\mathcal F})B^{1/2}\).
Here \(B=vF_\kappa\) is the complete original spatial gauge and
Majorana Fock density (not its gauge-only factor), positive and
boundedly invertible at fixed finite spatial cutoff and
\(m>-1\), \(\mathcal F\) the finite Fock space, \(K\) the product
of central one-link electric convolutions with
\(k(g)=\exp(\beta\operatorname{Tr}_{\mathbf2}g/2)\), and the
same Gauss projection acts on gauge **and** Fock factors.
The ordinary physical trace closes the original AP seam.
A gauge class mark on one crossing plaquette changes \(K\) on
that bond from \(k\) to \(k\chi_1\), leaving \(B\), the temporal
holonomy, and the combined Gauss projection unchanged; this
is the actual [crossing mark construction][cross], §2.
All \(K\)'s below implicitly tensor by the unchanged identity
on \(\mathcal F\). The neutral subspace is infinite dimensional:
take spatial plaquette characters of unbounded spin tensored with
the invariant empty Fock state; orthogonality uses Haar on one
independent plaquette edge. Each strictly positive \(a_j\) makes
\(K\), hence \(T\), injective.

Put \(a_j=\int k(g)\chi_j(g)\,dg\), with \(j=0,1/2,1,\dots\),
dimension \(n=2j+1\). Thus \(K\)'s one-link multiplier is \(a_j/n\).
The crossing insertion of \(\chi_1(g)=\operatorname{Tr}_{Ad}g\)
has ratio
\[
 b_j^{\rm el}=\frac{\int k(g)\chi_1(g)\chi_j(g)\,dg}{a_j}
       =\frac{a_{j-1}+a_j+a_{j+1}}{a_j}\quad(j\ge1),                 \tag{3}
\]
For \(j=0\) the numerator is \(a_1\), and for \(j=1/2\) it is
\(a_{1/2}+a_{3/2}\).
All terms are nonnegative. For completeness the character/Weyl
class integral, or Fourier expansion of the exponential, gives
\[
 a_j=I_{n-1}(\beta)-I_{n+1}(\beta)
     ={2n\over\beta}I_n(\beta),\qquad
 I_n(\beta)=\sum_{k\ge0}\frac{(\beta/2)^{2k+n}}{k!(n+k)!}.
\]
The difference equality follows by subtracting consecutive Fourier
series; in the second equality the recurrence follows by shifting the
series index. Comparing terms of \(I_{n-2}\) and \(I_n\) at the
same nonnegative \(k\) yields \(I_{n-2}/I_n\ge
4n(n-1)/\beta^2\). Therefore \(b_j^{\rm el}\ge
4(n-2)(n-1)/\beta^2\) for \(j\ge1\).

Let \(R=\sum_e b^{\rm el}_{j_e}\) on the finite number of spatial
positive links, so marking all temporal plaquettes of **one**
gap once is \(U_t=B^{1/2}K^{1/2} R K^{1/2}B^{1/2}\). The ratios,
\(R\), and \(K\) commute with the Gauss projection. \(R\ge0\) and
its bounded sublevel projectors have finite rank by the growth
in (3), finite Peter–Weyl multiplicities and finite Fock dimension.
Restricting to the combined Gauss invariants keeps this property. \(U_t\) is bounded
and trace class: each marked class convolution multiplies the
smooth kernel by a fixed character, with nonnegative absolutely
summable positive character coefficients. With \(S=K^{1/2}B^{1/2}\)
the polar isometry \(V\) in \(S=VT^{1/2}\) is unitary on
the neutral space, since both kernels are zero and both ranges
dense there. Hence, on a normalized transfer eigenvector \(\phi_i\),
\[
 \frac{\langle\phi_i,U_t\phi_i\rangle}{\lambda_i}
                  =\langle V\phi_i,R\,V\phi_i\rangle_{\rm form}.
\]
This only uses the quadratic form of the possibly unbounded \(R\),
not an assumption of bounded inverse transfer. Along a complete
transfer eigenbasis these diagonals tend to \(+\infty\), because any
finite-rank sublevel projection has norm tending to zero on the
orthonormal sequence \(V\phi_i\). This holds for energy-block
averages as \(\lambda\downarrow0\), with all eigenspaces finite.
By (2) or polynomial uniqueness of the corresponding finite
centered measure, the thermal mean per gap cannot be constant for
all integer periods \(N+h\) at any base \(N\) in the allowed range.
Equivalently the first distinct eigenvalue block whose average
differs from the top block also implies nonconstant consecutive
means for all sufficiently large periods at this fixed spatial box,
without a uniform threshold. The ordinary cubic spatial
coordinate rotations and translations act transitively on the
positive spatial bonds in a gap (traces invariant under reversing a
face), so period variation holds for the single local temporal
plaquette in the same signed Wilson–Majorana functional. Division is by the number of spatial bonds for a
one-gap mark; there is no additional \(N\) division there.

## 3. Direct original fixed degree-three local mass reader

Set \(F_x=\partial_{m_x}\operatorname{Tr}H^6\), with the trace
of the actual one-particle \(H=\gamma_5 D_W\) and uniform real
\(m\) after derivative. This is a bounded-width fixed-degree
scalar word roster at each cutoff, not the time-transfer
Hamiltonian. Periods \(>6\) exclude wrapping in the trace. With
\(u=m+4\), the zero/two-hop terms are gauge independent, the
six-hop term is independent of \(u\), and the genuinely
gauge-dependent four-hop coefficient is
\(12u^2\sum_p \chi_1(Q_p)\) by the actual [R180 spin count][r180],
\(c_3=3\), with both directed hops. Thus
\[
 \sum_x F_x=V\,b(u)+24u\sum_{p\ {\rm all\ faces}}\chi_1(Q_p) ,
\]
with an additive local flat polynomial \(b(u)\) independent of
temporal period at these sizes. Translation, including seam repair
for the closed words, gives the corresponding local mean. The
extra spatial plaquette sum in the mean per gap is a **bounded**
gauge scalar multiplication \(M_s\) on the full physical
slice, commuting with \(B\) as a scalar on its Fock fiber.
The insertion can be written as \((M_sT+TM_s)/2\); its normalized
diagonal is \(\langle\phi_i,M_s\phi_i\rangle\). Thus it cannot
cancel the unbounded energy-block averages of the original
temporal mark. \(24u\ne0\) for \(m>-1\).
The argument of §2 applies directly to the temporal plus
spatial plaquette mean. Therefore for the exact marked local
reader \(F_x\), (2) gives \(M_{\rm cen}>0\) and \(M_0>0\) in
the original transfer at every such \(m\), whatever padded
strip is used for its local finite roster. No comparison to
a positive gauge law or analytic continuation in mass is used
for this degree-three result.

## 4. Optional generic result for a broader fixed polynomial class

For fixed \(F_x=\partial_{m_x}\operatorname{Tr}p(H^2)\), any
fixed real polynomial \(p\) of degree \(d\ge3\) with leading
coefficient \(c\ne0\) (coefficients held fixed as \(m\) varies),
take periods \(>2d\) large enough for its reflected strip.
The highest gauge-dependent mass term after summing \(x\) and
subtracting the gauge-independent part is
\(4c\,c_d(2d-4)\,u^{2d-5}\sum_p\chi_1(Q_p)\), where
\(c_d=d(d-1)(2d^2-4d-3)/6\ne0\) is R180's signed spin count.
All additional gauge-dependent terms carry lower mass degree:
higher hops or lower-degree polynomial terms. They need not be
bounded in normalized *transfer* diagonal, so do not apply the
preceding direct proof to them unexamined.

An alternative suffices for generic nonvanishing. At the two
chosen fixed finite periods, the true Wilson–Majorana gauge
mean of this polynomial reader is a ratio of finite
polynomials in the uniform \(m\) (original signed Pfaffian,
positive normalized vacuum by AP trace for real \(m>-1\)).
After subtracting the exactly gauge-independent part and
dividing by the leading prefactor, its large-positive-mass
limit is the original pure Wilson total plaquette mean per
site. Indeed the top coefficient of the Pfaffian is independent
of the gauge field and everything else is a bounded field
polynomial at fixed volume before extracting its mass degree.
Sections 2–3 with the one-dimensional trivial Fock factor
prove a nonzero pure period difference at some \(h\) for the
same spatial box and \(\beta\). Since the actual difference is
then a nonzero rational function of \(m\), it has only finitely
many real zeros at that chosen pair of periods. Equation (2)
yields a positive original elastic mass away from this finite
set. This does not affect the direct all-mass cubic theorem.
No result for growing-degree or trajectory-dependent
coefficients by inference.

**Scope.** This is a result in the true Wilson–Majorana law for
specific allowed scalar readers, not a pure-gauge toy
counterexample, but it concerns a positive self-reflected
elastic part, not the mixed \(D_\beta,J_\beta,S_i\) angular
response. It forbids a blanket deletion of every scalar elastic
term. Exact cancellations between the actual mixed sources
remain possible. It neither pays the \(\min(N,1/|x|)\) low-band
susceptibility of R183 nor asserts an interaction, grade change,
all-AP transfer, or physical D06 limit. #534's distinct Dirac
projection above physical inverse side and extensive sign
comparison do not give such a rate.

[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4054ddf993dc4f64fbb61862113b0a1877ed64b1/n1/research/november_majorana_transfer_20261201/signed_pressure_dec12_inputs/source_transfer_theorem.md
[rect]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4054ddf993dc4f64fbb61862113b0a1877ed64b1/n1/research/november_majorana_transfer_20261201/wilson_signed_pressure_dec12.md
[cross]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4054ddf993dc4f64fbb61862113b0a1877ed64b1/n1/research/joint65_20261211/wilson_all_periods_dec12.md
[two]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c/n1/research/joint65_20261211/wilson_two_interval_limit_dec12.md
[r180]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b114db28ad688ff252a0eaf2b310e389b8ea0dd3/n1/research/november_d06_rotation_recovery_20261203/tested_lie_bracket180.md
