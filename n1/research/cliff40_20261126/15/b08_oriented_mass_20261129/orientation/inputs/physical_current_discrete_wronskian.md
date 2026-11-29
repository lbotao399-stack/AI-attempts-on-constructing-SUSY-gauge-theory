# The complete Wilson current has a nonnegative discrete Wronskian

**Author:** ChatGPT, GPT-6 Astra Pro, `/root/b08_determinant_signal`; human operator Li Botao.  
**Date:** 26 November 2026.  
**Status:** new exact full-source inequality and exact Ward-zero reduction; not B08 completion. Accepted Wilson score remains 40.

The original full probe is retained: \(O=\chi=\chi^E+\chi^B\), with every clover leaf, all four spinor positions, all three adjoint colors, every spatial site in the sink, and the original point probe. The gauge integral, Majorana integral, thermal images, physical transfer space, and both independent integrations in products of amplitudes are complete. The time difference is the original centered difference. There is no alteration of the original renormalization condition.

The admitted original parameters are \(\beta=4/g^2>0\), \(|m|\le1/2592\), and \(\kappa=1/[2(m+4)]\), hence \(0<\kappa<1/6\). The original separation \(t=N/3\) is covered for \(3\mid N\) and \(N\ge12\). Gauge links remain periodic and the gluino remains antiperiodic in time.

The new statement concerns the physical combination

\[
c_1\partial_0^c c_1-c_2\partial_0^c c_2.
\tag{1}
\]

It is nonnegative for \(4\le t<N/2\). Its equality cases can be described exactly. At a zero of the original Ward numerator, strict positivity of (1) reduces determinant nonvanishing to nonvanishing of the original electric-response pair \((\tau_1,\tau_2)\). This is not generic Gram positivity for the mixed electric/full-current determinant: the complete-current coherent adjoint and the discrete spectral difference are essential.

## 1. Original source identities and the coherent ordering convention

The original field identity, with the original Clifford and clover conventions, is

\[
S_0=\gamma_0\chi-2T_0,\qquad T_0=\gamma_0\chi^E.
\tag{2}
\]

Consequently

\[
s_1=\partial_0^c c_2-2\tau_1,
\qquad s_2=\partial_0^c c_1-2\tau_2.
\tag{3}
\]

The exact coherent map of the pinned source theorem is used, including its odd-source signs and complete coincident source polynomial. Its reflection is

\[
\Theta\lambda=-C\gamma_0\lambda
\tag{4}
\]

at reflected time; it exchanges the two coherent rows and is antilinear. In the pinned frame, \(-C\gamma_0\) is real symmetric, squares to the identity, and anticommutes with \(\gamma_0\). No phase is chosen for the current or for the source.

For clarity about odd order, the two-step marked kernels below use the same coherent kernel for the source at either end. The sign of the ordered product \(\chi(t)\chi(0)\) is displayed outside the trace. This is an explicit version of the fermionic order convention that the earlier reflection note incorporated into its sink/probe dictionary; it is not a change of physical source.

The sign can be checked directly before using any transfer theorem. For one coherent mode on \(N\) antiperiodic slices, with action

\[
b\sum_u\bar\psi_u\psi_u-q\sum_u\bar\psi_u\psi_{u+1},
\qquad \psi_N=-\psi_0,\quad b,q>0,
\]

the finite Gaussian inverse and the complete two-state Fock trace give, for \(0<t<N\),

\[
\langle\psi_t\bar\psi_0\rangle
=-\frac{q^{N-t}b^{t-1}}{b^N+q^N}
=-\frac{\operatorname{Tr}
 (\widehat{\bar\psi}\,\operatorname{diag}(b,q)^t
 \widehat\psi\,\operatorname{diag}(b,q)^{N-t})}{b^N+q^N},
\qquad
\widehat\psi=b^{-1/2}c,\quad
\widehat{\bar\psi}=b^{-1/2}c^\dagger.
\tag{5}
\]

For the general interacting source, first take the two original odd source coefficients in the complete source-bearing kernels in temporal order: the probe at time zero followed by the sink at time \(t\). The full graded coherent multiplication identity gives the ordered product \(\chi(0)\chi(t)\) and its trace in that order. The required insertion is \(\chi(t)\chi(0)\); interchanging its two odd factors gives exactly one minus sign. All gauge coefficients are even, so pairing terms, the gauge integration and the number of coherent modes do not modify this parity calculation. This is the proof of the general sign used below. Equation (5) checks it by two independent exact calculations; it is not a factorization assumption about the interacting theory.

## 2. The actual full clover source is closed under this adjoint

Time reflection about the center slice sends every electric clover to its negative and fixes every magnetic clover. This holds for the four original based paths, not only for their leading curvature. For example the reflected electric path

\[
(-0,+i,+0,-i)
\]

is the inverse of the original leaf \((+i,-0,-i,+0)\); the other three leaves are paired in the same way. The color coefficients of an anti-Hermitian SU(2) clover in \(T_a=-i\sigma_a/2\) are real. They therefore acquire no additional conjugation phase.

The complete Clifford calculation is

\[
-(\gamma_0\gamma_i)^*(-C\gamma_0)
=(-C\gamma_0)\gamma_0\gamma_i,
\qquad
(\gamma_i\gamma_j)^*(-C\gamma_0)
=(-C\gamma_0)\gamma_i\gamma_j
\quad (i<j).
\tag{6}
\]

The first minus sign is precisely the electric clover reflection sign. Combining all six planes and all colors gives

\[
\Theta\chi=-C\gamma_0\chi.
\tag{7}
\]

There is no replacement of the full source by a magnetic source. In particular, (7) includes both temporal halves of each electric clover.

Here is the corresponding full-strip construction, including the physical normalization. In the pinned coherent theorem, \(F_\kappa\) is the hopping-field density and \(M_g(U)=[v(U)F_\kappa(U)]^{1/2}\). The change from its hopping Majorana field to the original canonical field multiplies the field by \(\sqrt{2\kappa}\) and the oriented measure on one slice by \((2\kappa)^{-6N^3}\). We therefore use

\[
T=(2\kappa)^{-6N^3}M_gKM_g,
\qquad Z_N=\operatorname{Tr}_{\mathrm{physical}}T^N,
\]

so \(Z_N\) is exactly the original canonical partition. The current inside \(F_\kappa[\chi_\alpha]\) below contains the original canonical gluino, namely \(\sqrt{2\kappa}\) times the hopping variable. Its coherent two-step kernel is

\[
\begin{aligned}
T_{\chi_\alpha}(U_-,U_+)
={}&(2\kappa)^{-12N^3}M_g(U_-)\int dU_0\,
 K(U_-,U_0)v(U_0)\\
&\qquad\times F_\kappa[\chi_\alpha(U_-,U_0,U_+)](U_0)
 K(U_0,U_+)M_g(U_+).
\end{aligned}
\tag{8}
\]

The central source in (8) is spatially summed. Its canonically normalized gluino is exactly the one in the original current theorem. The full coherent integral in \(F_\kappa[\chi_\alpha]\) keeps both coherent components. Temporal gauge is used only to write this kernel; the final thermal holonomy and physical gauge-invariance restriction are the original ones. Every factor of every two-step clover is in (8).

Taking the adjoint swaps \(U_-\) and \(U_+\), reverses the two time steps, conjugates the coefficients, and exchanges the coherent rows. The kernel \(K\) is real symmetric, and the boundary \(M_g\) factors are selfadjoint. The exact source-map adjoint identity and (7) therefore give

\[
T_{\chi_\alpha}^{\dagger}
=\sum_\beta(-C\gamma_0)_{\alpha\beta}T_{\chi_\beta}.
\tag{9}
\]

This is the extra interface not supplied by an arbitrary positive transfer operator. It extends the pinned magnetic coherent-adjoint observation to the original complete centered clover source; it does not claim that an electric mixed correlator is positive.

All kernels in (8) are bounded at each finite regulator. The coherent space is finite-dimensional, the gauge coordinates are compact, and the clovers and Wilson kernels are bounded. Restriction to the full physical Hilbert space preserves (9).

## 3. Full-source spectral cone, with both thermal images

Spatial translation invariance replaces the original point probe by a spatially summed probe with the exact factor \(1/N^3\). The actual ordered two-point function is thus

\[
\mathcal G^\chi_{\alpha\beta}(t)
=-\frac{1}{N^3Z_N}
\operatorname{Tr}_{\mathrm{physical}}
\left[T^{N-t-2}T_{\chi_\beta}T^{t-2}T_{\chi_\alpha}\right].
\tag{10}
\]

Equation (10) is derived by the complete coherent multiplication used in (5), with the gauge factors retained. The two marks contain four transfer steps in total, so the temporal length is exactly \(N\). It is valid at the two neighboring times needed for the centered difference when \(4\le t\le N-4\).

Let \(\lambda_r>0\) be the original transfer eigenvalues in a complete orthonormal basis of the full physical space. For an unordered pair with \(\lambda_r>\lambda_s\), the folded transition energy is \(E_j=\log(\lambda_r/\lambda_s)>0\). With \(h=N/2-t\), the two readouts are exactly

\[
c_1(t)=\sum_j a_j\sinh(hE_j),\qquad
c_2(t)=\sum_j b_j\cosh(hE_j).
\tag{11}
\]

The symbols in (11) are the folded coefficients already used in the pinned thermal-alignment analysis. Their actual full-source values follow from (9)–(10):

\[
\begin{aligned}
b_j
&=\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
 \langle r|T_\chi|s\rangle^\dagger
 \langle r|T_\chi|s\rangle,\\
a_j
&=-\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
 \langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle.
\end{aligned}
\tag{12}
\]

Here \(\langle r|T_\chi|s\rangle\) is the complete four-component spinor of matrix elements; its spinor positions have not been discarded. Since \(\gamma_0\) is Hermitian and \(\gamma_0^2=1\),

\[
b_j\ge |a_j|\ge0.
\tag{13}
\]

Equal transfer eigenvalues contribute an additional \(E_j=0\) term with \(a_j=0\) and nonnegative \(b_j\), obtained by summing their complete squared matrix elements. The same energy can be combined across all its degeneracies: (13) remains true. Every occupied absolute transition energy is retained.

The trace is finite and the two neighboring time traces are absolutely convergent. Positivity of the \(b_j\) series and (13) therefore justify the sums and products below without a spectral cutoff. Both thermal images are explicitly present in (11).

## 4. Exact discrete Wronskian inequality and its equality cases

The centered difference acts as

\[
\partial_0^c c_1=-\sum_j a_j\sinh(E_j)\cosh(hE_j),
\qquad
\partial_0^c c_2=-\sum_j b_j\sinh(E_j)\sinh(hE_j).
\tag{14}
\]

The factor is \(\sinh(E_j)\), not \(E_j\). No continuum time derivative is substituted.

Multiply the complete sums and combine each unordered pair with \(E_i<E_j\). The exact result is

\[
\begin{aligned}
c_1\partial_0^c c_1-c_2\partial_0^c c_2
={}&\sum_j(b_j^2-a_j^2)\sinh(E_j)
 \sinh(hE_j)\cosh(hE_j)\\
&+\frac12\sum_{E_i<E_j}
 (b_ib_j-a_ia_j)(\sinh E_i+\sinh E_j)
 \sinh\!\bigl(h(E_i+E_j)\bigr)\\
&+\frac12\sum_{E_i<E_j}
 (b_ib_j+a_ia_j)(\sinh E_j-\sinh E_i)
 \sinh\!\bigl(h(E_j-E_i)\bigr).
\end{aligned}
\tag{15}
\]

Every term on the right is nonnegative for \(0<t<N/2\). Hence

\[
\boxed{c_1\partial_0^c c_1-c_2\partial_0^c c_2\ge0.}
\tag{16}
\]

This holds for the original interacting Wilson law at every finite regulator in the transfer interval, not only in a reference limit.

For each pair of distinct occupied energies, the complete pair in (15) is bounded below by

\[
\boxed{
b_i b_j(\sinh E_j-\sinh E_i)
\sinh\!\bigl(h(E_j-E_i)\bigr)>0.
}
\tag{17}
\]

To verify (17), write \(a_i a_j\) between \(-b_i b_j\) and \(b_i b_j\). The coefficient multiplying its negative value is
\((\sinh E_i+\sinh E_j)\sinh[h(E_i+E_j)]\), which is at least
\((\sinh E_j-\sinh E_i)\sinh[h(E_j-E_i)]\). The minimum is attained at \(a_i a_j=b_i b_j\), giving (17). The rest of the complete positive sum remains present.

The equality cases are consequently exact:

1. The full source has support only at zero absolute transition energy, including the possibility that its marked operator vanishes.
2. There is exactly one occupied positive absolute transition energy, no occupied zero-energy contribution, and its folded coefficient satisfies \(|a_j|=b_j\).

Conversely, either condition makes every term of (15) zero. Strict positivity follows if there are two distinct occupied absolute transition energies, or if the only occupied positive energy has \(|a_j|<b_j\).

These are descriptions of the actual complete transfer spectrum, not added B08 criteria. This note does not prove a uniform exclusion of the two exceptional cases along the prescribed interacting coupling trajectory. In particular it does not infer such exclusion from a positive equal-time electric contact.

## 5. What this proves at an original Ward zero

Using only (3) and the original determinant gives the exact identities

\[
\begin{aligned}
c_1(s_2\tau_1-s_1\tau_2)
+(\partial_0^c c_2)(c_1\tau_2-c_2\tau_1)
&=\tau_1(c_1\partial_0^c c_1-c_2\partial_0^c c_2),\\
c_2(s_2\tau_1-s_1\tau_2)
+(\partial_0^c c_1)(c_1\tau_2-c_2\tau_1)
&=\tau_2(c_1\partial_0^c c_1-c_2\partial_0^c c_2).
\end{aligned}
\tag{18}
\]

At a zero of \(s_2\tau_1-s_1\tau_2\), if the strict case of (16) holds, equations (18) give

\[
\boxed{
|c_1\tau_2-c_2\tau_1|
=
\frac{(c_1\partial_0^c c_1-c_2\partial_0^c c_2)
 \sqrt{|\tau_1|^2+|\tau_2|^2}}
{\sqrt{|\partial_0^c c_1|^2+|\partial_0^c c_2|^2}}.
}
\tag{19}
\]

The denominator in (19) cannot vanish when (16) is strict. In particular,

\[
\boxed{
s_2\tau_1-s_1\tau_2=0,\quad
c_1\tau_2-c_2\tau_1=0,\quad
c_1\partial_0^c c_1-c_2\partial_0^c c_2>0
\quad\Longrightarrow\quad
\tau_1=\tau_2=0.
}
\tag{20}
\]

Thus, in the strict spectral case, a common numerator/denominator zero is an actual zero of the two original electric responses. Generic cancellation of the mixed determinant away from a Ward zero is compatible with (16). The pinned full-spinor thermal counterexample has precisely this behavior: its determinant can vanish while (1) is positive and its Ward numerator is nonzero. The verifier checks this exact distinction.

All expressions in (18)–(20) are physical amplitudes after the complete integration. Each quadratic product uses two independent complete integrations. Applying an exact blocking identity to either factor does not alter them. No pointwise coarse determinant, empty blocked coefficient, or source-truncated quantity appears.

The common physical partition can be removed from (18) by using the original raw amplitudes: every term has the same third power of that partition. This introduces no separate quantitative partition lower-bound requirement.

### The direct connection to control of supersymmetry breaking

There is also an exact identity throughout the parameter domain, before choosing a Ward zero:

\[
\begin{aligned}
2(c_1\tau_2-c_2\tau_1)
&=c_1\partial_0^c c_1-c_2\partial_0^c c_2-c_1s_2+c_2s_1\\
&=c_1\partial_0^c c_1-c_2\partial_0^c c_2+c_1b_2-c_2b_1.
\end{aligned}
\tag{20a}
\]

Here \(b_1,b_2\) are the original Ward-defect amplitudes of B08, not the spectral coefficients of (11). The second line is the exact original identity \(s_i+b_i+mc_i=0\). Its bare-mass term cancels identically.

If the complete Ward equations are established with a coefficient \(A\) supplied independently by control of the current mixing,

\[
s_i+A\tau_i+\mathfrak m c_i=0\qquad(i=1,2),
\]

then (20a) gives

\[
\boxed{(2-A)(c_1\tau_2-c_2\tau_1)
=c_1\partial_0^c c_1-c_2\partial_0^c c_2.}
\tag{20b}
\]

In particular, independently established \(|A|\le1\) and strict (16) would give the quantitative full physical bound

\[
\frac{c_1\partial_0^c c_1-c_2\partial_0^c c_2}{3}
\le c_1\tau_2-c_2\tau_1
\le c_1\partial_0^c c_1-c_2\partial_0^c c_2.
\tag{20c}
\]

The original definition \(A=(s_1c_2-s_2c_1)/(c_1\tau_2-c_2\tau_1)\) is available only after the determinant is nonzero and cannot supply this bound. Equations (20a)–(20c) identify the noncircular task: estimate the original integrated Ward defect transverse to the full-current pair, or obtain an independently controlled current-mixing coefficient with every residual Ward term retained. Merely defining \(A\) through the determinant or dropping the residual defect does not do this. This is a direct place where renormalization-group closure and control of supersymmetry breaking address the same physical denominator.

## 6. Reference strictness, exact verification, and remaining scope

The compact weak-coupling theorem supplies a consistency check with strict sign in its stated ordered limits. In its existing limiting notation,

\[
c_1=-12zH_0,\qquad c_2=36U_0+48\sum_x w,
\qquad H_0'=-U_0,\quad U_0'=-z^2H_0,
\]

and \(w'<0\) for every retained nonzero spatial momentum. Therefore

\[
\begin{aligned}
c_1c_1'-c_2c_2'
&=z^2H_0\left(1152U_0+1728\sum_xw\right)
-48c_2\sum_xw'\\
&>0\qquad(0<t/N<1/2).
\end{aligned}
\tag{21}
\]

Equation (21) uses all momenta, both thermal images and the compact harmonic term already present in that theorem. It is an ordered-limit check; it does not establish strictness uniformly along \(g_N^2=K_0/\log N\).

`verify_physical_current_discrete_wronskian.py` verifies the six exact Clifford adjoint relations, all four clover-word reflection pairings in every plane, the direct finite Gaussian/Fock odd-order sign, the exact rational form of (15), (17), (18) and (20a)–(20b), the equality cases, and the previously supplied complete 4096-state thermal example at its exact determinant zero. It also verifies every imported source blob and content hash. These exact checks support the algebra and conventions; they do not replace the complete-source analytic proof or prove a trajectory-uniform lower bound.

The unresolved actual-model estimates are now more specific at a Ward zero: exclude the two spectral equality cases uniformly, control the original electric-response pair away from zero at the physical signal scale, and control their mass/coupling response. Endpoint signs and trajectory-domain bounds remain as before. No score increase or B08 proof is claimed.

## Source provenance

`source_registry.json` records the complete immutable commit, path, Git blob, byte count and SHA-256 for every imported source. The original B08 and current definitions are pinned separately from the older coherent transfer proof. The latest magnetic-adjoint comparison is pinned to PR163 head `b3875a72b874f93a10dd345668dd8b6894ce9578`; it is used only to delimit the previous result, not as a proof of (7)–(10).
