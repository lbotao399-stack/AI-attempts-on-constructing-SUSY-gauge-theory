# Negative mass does not remove the complete source residual

2 December 2026, America/Los_Angeles. Human operator: Li Botao.
Author: OpenAI ChatGPT, GPT-6 Astra Pro, agent
/root/negative_bridge.
Task `cliff40-16`, Issue #150, original Wilson–Majorana B08.3.
Main observed at `496b64b7c802cf87e13431a8b22630ea45a352a2`;
scientific residual input is PR #292 at
`175d1825003cf957dd692fd52cec038b13e402d8`.

**Status: preservation of two failed endpoint shortcuts.** This note
extends the existing temporal factorization to every `-1<m<0`,
with its sharp coefficient ratio, and proves that the already explicit
sufficiently negative heavy-mass region has a positive original Ward
numerator. Neither statement supplies the required negative endpoint.
No score or acceptance statement is changed.

## 1. Source and normalization

All shift, gamma, curvature, source and Pfaffian conventions are those
of the original [current and full Ward identity][current], equations
(2), (4), (9), (10), (13), and (19). The original temporal shift
`T_0` is unitary and includes the antiperiodic seam;
`nabla_0^c=(T_0-T_0^dagger)/2`. No spinor or gauge sector is
removed. The native negative-mass identity at `m=-1/2` is
the already published [residual note][residual].

The November source is read at the actual definition
`SourceRead.TaperHol.Matches`, [QCD Calibration.lean,
lines 59–106][november]. Its `test` divides the marked density by
the unmarked density on a prescribed family of test profiles, and
`Matches` explicitly requires that denominator to be invertible
near the trivial profile and matches derivatives at zero. This is not
an estimate for the complete signed Majorana current at a negative
mass. The following calculation preserves the original Majorana
normalization and isolates a supplier that this local calibration
definition does not provide.

## 2. The exact full-spinor identity for every negative mass above minus one

For `-1<m<0`, the full matrix decomposes exactly as

\[
\begin{aligned}
D_W(m)={}&
1+m-\frac{T_0+T_0^\dagger}{2}+\gamma_0\nabla_0^c\\
&+\sum_{i=1}^3
\left[1-\frac{T_i+T_i^\dagger}{2}+\gamma_i\nabla_i^c\right].
\end{aligned}
\tag{1}
\]

The complete spatial Wilson and Dirac terms remain on the second line.
Unitarity and commutation with the gamma matrix give

\[
\left(\frac{T_0+T_0^\dagger}{2}\right)^2
-(\nabla_0^c)^2=I,\qquad
[\gamma_0,T_0]=0,\qquad \gamma_0^2=I.
\tag{2}
\]

Multiplication of the two complete temporal factors gives

\[
\begin{aligned}
&\left[1+m+\frac{T_0+T_0^\dagger}{2}
                     +\gamma_0\nabla_0^c\right]
 \left[1+m-\frac{T_0+T_0^\dagger}{2}
                     +\gamma_0\nabla_0^c\right]\\
={}&(1+m)^2I
+2(1+m)\gamma_0\nabla_0^c
+(\nabla_0^c)^2
-\left(\frac{T_0+T_0^\dagger}{2}\right)^2\\
={}&m(2+m)I+2(1+m)\gamma_0\nabla_0^c .
\end{aligned}
\tag{3}
\]

Consequently

\[
\boxed{
\nabla_0^c+\frac{m(2+m)}{2(1+m)}\gamma_0
=
\frac{\gamma_0}{2(1+m)}
\left[1+m+\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right]
\left[1+m-\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right].}
\tag{4}
\]

At `m=-1/2`, the coefficient on the left is exactly
`-3/4`, reproducing the earlier result.

The operator
\((T_0+T_0^\dagger)/2+\gamma_0\nabla_0^c\) is unitary:
its adjoint product is the left side of (2).
Thus the complete left factor on the right of (4) satisfies

\[
\left\|
\frac{\gamma_0}{2(1+m)}
\left[1+m+\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right]\right\|
\le\frac{2+m}{2(1+m)}.
\tag{5}
\]

The coefficient against which this factor is to be compared has
positive magnitude \(-m(2+m)/[2(1+m)]\). The exact ratio of the
sharp uniform bound in (5) to that magnitude is

\[
\boxed{
\frac{\dfrac{2+m}{2(1+m)}}
     {\dfrac{-m(2+m)}{2(1+m)}}
=\frac1{-m}>1,\qquad -1<m<0.}
\tag{6}
\]

This is a sharp uniform operator envelope, not a lower bound for the
actual integrated residual. To check sharpness without changing the
thermal spin structure, use a flat connection with every temporal
fundamental link \(\exp[(\pi/N)T_3]\). Its adjoint holonomy has
eigenvalue minus one on the complexified color plane perpendicular to
\(T_3\). An antiperiodic temporal Fourier mode with phase
\(\exp(i\pi x_0/N)\), paired with the opposite adjoint phase, is an
eigenvector of the full covariant temporal shift with eigenvalue one.
On that subspace, \(\nabla_0^c=0\) and the norm in (5) equals its right
side. Complexification here only tests the norm of the full real
color operator; it deletes no field. The clover vanishes on this flat
test connection, so this norm sharpness is not a claim about an
inserted current there.

For completeness, the exact temporal singular bound is

\[
\begin{aligned}
&\left[1+m-\frac{T_0+T_0^\dagger}{2}
                  +\gamma_0\nabla_0^c\right]^\dagger
 \left[1+m-\frac{T_0+T_0^\dagger}{2}
                  +\gamma_0\nabla_0^c\right]\\
&\quad=\big[(1+m)^2+1\big]I
        -(1+m)(T_0+T_0^\dagger)
\ge m^2I.
\end{aligned}
\tag{7}
\]

This bounds the temporal factor only. It is not a gap for (1)'s full
Wilson matrix.

## 3. Complete cofactors, contacts, and the unchanged source difference

On an invertible background, use (1) in (4) and multiply by the full
inverse. The exact identity is

\[
\begin{aligned}
&\left(\nabla_0^c+\frac{m(2+m)}{2(1+m)}\gamma_0\right)D_W(m)^{-1}\\
={}&\frac{\gamma_0}{2(1+m)}
\left[1+m+\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right]\\
&-\frac{\gamma_0}{2(1+m)}
\left[1+m+\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right]
\sum_{i=1}^3
\left[1-\frac{T_i+T_i^\dagger}{2}+\gamma_i\nabla_i^c\right]
D_W(m)^{-1}.
\end{aligned}
\tag{8}
\]

Multiply (8) by the original oriented
\(\operatorname{Pf}(CD_W(m))/\operatorname{Pf}(C)\).
The inverse entries then become the entire original two-source
Pfaffian cofactors. Clearing the scalar denominator \(2(1+m)\)
makes the assertion polynomial in the original matrix entries and
mass. The skew-matrix cofactor identity therefore extends it through
every singular background. All compact links and the signed gauge
integral remain.

The first term on the right of (8) is a contact with temporal support
\(0,1,-1\). For the original two site currents at \(t=N/3\), with
\(3\mid N\) and \(N\ge36\), that contact has disjoint support.
For additional ordered source rows, every contact is instead retained
with the original left Berezin derivative and its sign
\((-1)^{r-1}\) at the \(r\)-th replaced row.

The ordinary derivative of the entire original clover current also
retains the exact coefficient difference

\[
\begin{aligned}
\partial_0^c\sum_a\gamma(F^a)\lambda^a
={}&\sum_a\gamma(F^a)(\nabla_0^c\lambda)^a\\
&+\frac12\sum_a\left[
\gamma((T_0F-F)^a)(T_0\lambda)^a
-\gamma((T_0^\dagger F-F)^a)(T_0^\dagger\lambda)^a
\right].
\end{aligned}
\tag{9}
\]

Curvature transport is periodic; gluino transport retains its
antiperiodic seam. Neither term in the second line is an unchanged
current times a scalar plaquette function. The electric curvature
Clifford coefficient anticommutes with \(\gamma_0\), while its
magnetic coefficient commutes. The entire spatial marked source in
(8), the coefficient differences in (9), and the full Ward force,
Wilson, Bianchi, product and point-split cubic terms still require
their original treatment.

In particular, taking \(m\) to minus one from above gives

\[
\lim_{m\downarrow-1}\frac1{-m}=1.
\tag{10}
\]

The expression in (10) never tends to zero. At \(-1/2\) it equals
two. Moving closer to minus one thus improves this coefficient ratio
by at most a factor two; it does not itself control the spatial
marked source. At the same time the original one-bond
canonical-density derivative budget \(6/(1+m)\) and the two-incident-bond
budget \(12/(1+m)\) diverge. No uniform endpoint estimate follows by
combining a growing temporal coefficient with a density bound whose
mass dependence has been suppressed.

## 4. The opposite heavy-mass limit has the wrong numerator sign

This section concerns the original finite polynomials, without
extending the \(m>-1\) positive-transfer theorem.

The pinned [complete numerator calibration][numerator], equation (3),
proves

\[
\deg_m P_N=12N^4-2t,\qquad
[m^{12N^4-2t}]P_N=-2B(t-1)E(t-1)>0.
\tag{11}
\]

The source's \(B\) and \(E\) are the complete original static
magnetic and electric coefficient integrals. Every product defining
\(P_N\) is a product of two independently integrated amplitudes.
Since \(t=N/3\) is an integer, the degree in (11) is even.
The actual original numerator is consequently positive at both
sufficiently large positive and sufficiently large negative mass.

The already explicit [positive endpoint proof][heavy] makes this
last assertion quantitative on the same declared family
\(\beta_N=4\log N\). Retain its existing mass \(m_N^+\), namely

\[
m_N^+=1+2\cdot24^{12N^4}N^{192N^4}(416N)^{4N/3}.
\tag{12}
\]

Its equations (6), (12), and (13) give the common positive leading
coefficient floor
\(288/[N^{192N^4}(416\log N)^{4N/3}]\), and a strict upper bound
\(512\cdot24^{12N^4}\) for the sum of the absolute lower coefficients.
For every \(m\le-m_N^+\), the even degree in (11) therefore gives

\[
\begin{aligned}
P_N(m)
&\ge |m|^{12N^4-2t-1}
\left[
\frac{288|m|}
 {N^{192N^4}(416\log N)^{4N/3}}
-512\cdot24^{12N^4}
\right]\\
&\ge
\boxed{\frac{288|m|^{12N^4-2N/3-1}}
 {N^{192N^4}(416\log N)^{4N/3}}>0.}
\end{aligned}
\tag{13}
\]

The second step uses precisely the original endpoint comparison

\[
\frac{288(m_N^+-1)}
 {N^{192N^4}(416\log N)^{4N/3}}
=576\cdot24^{12N^4}
  \left(\frac{N}{\log N}\right)^{4N/3}
>512\cdot24^{12N^4}.
\tag{14}
\]

The determinant polynomial has odd degree \(12N^4-2t-1\) and
positive leading coefficient at least the same floor. The same
complete coefficient bound yields

\[
\widehat\delta_N(m)
\le-\frac{288|m|^{12N^4-2N/3-2}}
 {N^{192N^4}(416\log N)^{4N/3}}<0,
\qquad m\le-m_N^+.
\tag{15}
\]

Thus a negative value of the algebraic quotient
\(P_N/\widehat\delta_N\) there comes from the denominator sign.
It is not the required negative original numerator.

There is no normalization loophole in (13). For \(m<-8\),
\(\|D_W(0)\|\le8\) gives
\(\sigma_{\min}(D_W(m))\ge |m|-8\).
The real oriented Pfaffian cannot vanish anywhere on the connected
mass half-line \((-\infty,-8)\) at a fixed original gauge background.
Its leading coefficient is one and its degree \(6N^4\) is even, so

\[
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
\ge (|m|-8)^{6N^4}>0.
\tag{16}
\]

Reality is the original adjoint-Majorana reality; the modulus bound
follows by taking the square root of the full determinant modulus.
Each of the \(6N^4\) original plaquettes has Wilson action in \([0,2]\)
in the exponent with coefficient \(\beta\). Normalized product Haar
measure then gives

\[
Z_N(m,\beta)\ge
e^{-12\beta N^4}(|m|-8)^{6N^4}>0.
\tag{17}
\]

Consequently (13) also has positive sign in the original normalized
units \(P_N/Z_N^2\). These distant negative masses lie outside the
\(m>-1\) transfer interval and the original critical-mass cap.
Equations (13)–(17) do not provide a continuous regular quotient
across the intervening determinant zeros or a usable critical root.

## 5. Scientific outcome and check scope

Equations (4)–(10) preserve the full negative-mass temporal reduction
and show why the limit \(m\downarrow-1\) does not remove its required
source estimate. Equations (11)–(17) rule out sufficiently large
negative mass as a shortcut to the required negative numerator.
The actual sign \(P_N(-1/2,4\log N)<0\) remains open.

The adjacent exact checker verifies the full temporal Laurent
identity for both eigenvalues of the original \(\gamma_0\), the
temporal adjoint-product identity, the rational coefficient ratio,
the even and odd degree arithmetic, and the inherited endpoint
constant comparison. Testing both gamma eigenvalues verifies this
operator identity because the temporal shift commutes with
\(\gamma_0\); it is not a projection of the physical source or
integral. The gauge/Pfaffian norm argument and all-cutoff statements
are analytic proofs above. No interacting Haar integral, continuum
limit, or formal proof-assistant verification is claimed.

[current]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[residual]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/175d1825003cf957dd692fd52cec038b13e402d8/n1/research/november_b08_ward_sign_20261202/native_heavy_spin_residual.md
[numerator]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/tuning/sources/full_ward_numerator_calibration.md
[heavy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/mass/complete_heavy_mass_polynomial_margin.md
[november]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean

