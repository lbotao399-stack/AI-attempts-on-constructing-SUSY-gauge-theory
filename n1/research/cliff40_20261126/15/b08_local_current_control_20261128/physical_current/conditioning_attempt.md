# Physical electric and magnetic source independence: a retained conditioning attempt

28 November 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, /root/physical_current. Original Wilson–Majorana B08.2.2.2, Issue 149, input 201720ebb3bd51c92b7aa53740ef96082a27a7e5. The coordinating /root identified the positive-matrix obstruction in section 3. Distinct internal AI review is recorded separately. This note changes no score and adds no primary finite-check count.

## 1. A new actual-model corollary of physical faithfulness

Keep the original complete currents

\[
\chi=\chi^E+\chi^B,\qquad
\chi^E=\sum_{i,a}\gamma_0\gamma_iF_{0i}^a\lambda^a,
\qquad
\chi^B=\sum_{i<j,a}\gamma_i\gamma_jF_{ij}^a\lambda^a.
\tag{1}
\]

For 3 dividing N, N at least 12, beta positive and |m| at most 1/2592, their two complete two-step marked columns T_(chi^E) and T_(chi^B) are linearly independent on the original physical Hilbert space. All four output spinor positions, all Fock states, every compact link and the original Gauss condition are retained.

The same assertion holds for the two columns consisting of the full current and its electric part. Consequently their complete positive thermal Gram matrix is strictly positive definite at each admitted finite parameter and every integer 4<=t<=N-4. In the existing full-spinor thermal form,

\[
\langle\Phi,\Psi\rangle_t=
\frac1{N^3Z_N}\sum_a\operatorname{Tr}_{\rm physical}
\left[T^{N-t-2}(T_{\Phi_a})^\dagger T^{t-2}T_{\Psi_a}\right],
\tag{2}
\]

this says

\[
\boxed{
\begin{pmatrix}
\langle\chi^E,\chi^E\rangle_t&\langle\chi^E,\chi^B\rangle_t\\
\langle\chi^B,\chi^E\rangle_t&\langle\chi^B,\chi^B\rangle_t
\end{pmatrix}>0.}
\tag{3}
\]

Equation (2) uses the original partition and complete physical transfer. Its positivity is the original two-step source theorem, not positivity of a background Pfaffian.

## 2. Proof using physical test sections, without a kernel inference

The pinned faithfulness proof [1, sections 2–4] gives the exact common outer factors of the two marked columns. Between these factors, the magnetic part is the complete multiplication v F_kappa[sum_x chi^B(x)], while the electric part is

\[
\frac1\beta\sum_{x,i,j}\gamma_0\gamma_i
\{D_i^j,vF_\kappa[\lambda^j(x)]\}.
\tag{4}
\]

Every derivative of the complete coefficient, both electric half-clovers and the original coherent ordering remain in (4). Suppose a scalar linear combination of the two marked columns vanished on the physical space. The already proved smoothing-injectivity argument of [1, section 3] then makes the corresponding first-order middle expression vanish on every smooth physical section. This argument uses injectivity and formal adjoints, not an inverse transfer or an unaveraged kernel identity.

Commute that expression with the same gauge-invariant plaquette-trace multiplication f used in [1]. The magnetic multiplication and all coefficient-derivative terms commute with f. What remains is the coefficient of the electric column times

\[
\frac{2v}{\beta}F_\kappa\!\left[
\sum_{x,i,j}\gamma_0\gamma_i(D_i^j f)\lambda^j(x)
\right].
\tag{5}
\]

The inherited physical witness proves that every full spinor row in (5) is nonzero on the physical space. Thus the electric scalar coefficient must vanish.

The magnetic column has its own explicit witness on that same original configuration. Its outgoing direction-1 link at the spatial origin is i sigma_3, its outgoing direction-1 link at 2e_3 is i sigma_1, and all other spatial links are the identity. At the site e_2, the four ordered leaves of the (1,2) clover are

\[
(I,I,I,i\sigma_3),\qquad
F_{12}(e_2)=\frac{i\sigma_3}{4}=-\frac12T_3,
\qquad F_{13}(e_2)=F_{23}(e_2)=0.
\tag{6}
\]

Here e_i denotes one lattice step in the already specified spatial direction i. Equation (6) follows directly from the four original clover paths; the second nonidentity link is outside these paths. Therefore the complete magnetic source sum contains the nonzero four-spinor coefficient

\[
-\frac12\gamma_1\gamma_2\lambda^3(e_2),\qquad
\left(-\frac12\gamma_1\gamma_2\right)^\dagger
\left(-\frac12\gamma_1\gamma_2\right)=\frac14I_4.
\tag{7}
\]

All its other site/color terms remain. Their distinct original Grassmann variables cannot cancel the coefficient (7). The complete coherent source-map isomorphism of [1, section 1] therefore makes this a nonzero Fock multiplication.

As proved for exactly this configuration in [1, section 4], its stabilizer is the center, acting trivially on the adjoint Fock space. The two noncommuting loop axes and an identity-link spanning tree extend arbitrary Fock values to smooth physical sections near it. A nonzero value of the multiplication in (7) is therefore detected by a physical section on an open set of positive Haar measure. This proves that the magnetic scalar coefficient also vanishes. The marked columns are linearly independent on the actual physical space.

Finally, (2) is a sum of squared Hilbert–Schmidt norms after multiplication by positive powers of the injective physical transfer. A zero norm of a scalar column combination forces that bounded marked combination to vanish, since the transfer powers have dense range. The proved independence gives (3). This proves strictness only at each finite parameter; no numerical or cutoff-uniform lower bound for its determinant has been obtained.

## 3. Why this does not establish the required two readouts

Strict positivity of (3) does not force a nonzero mixed electric/full-current correlation. Already the positive matrix

\[
\begin{pmatrix}1&-1\\-1&2\end{pmatrix},\qquad
\det=1,
\tag{8}
\]

has the first column orthogonal to the sum of the two columns in its Gram interpretation: 1-1=0. Equation (8) is only a logical counterexample to that inference, not a Wilson field or a physical positivity anchor. The original tau_1 and tau_2 are centered time derivatives of mixed electric/full-current readouts, so the actual theorem (3) supplies no nonvanishing or quantitative lower bound for their pair.

Likewise, independence of two marked operators does not determine the transfer-energy differences occupied by their sum. The complete canonical example in [2, section 4], with all six modes given transfer rate two, admits independent electric and magnetic columns while its full current occupies the single absolute energy log 2. This observation concerns that retained complete auxiliary algebra; it is not a Wilson counterexample. No four-time variance lower bound follows from source independence.

The precise actual-model exclusion still missing is the possible full physical identity

\[
T^2T_\chi-2\cosh(E)\,TT_\chi T+T_\chi T^2=0
\tag{9}
\]

for a single nonnegative absolute energy E, including E=0. The existing local commutator proves faithfulness and the independence above. It does not prove the failure of (9). A high-representation argument would have to work with physical Gauss-invariant states and the complete interacting transfer; comparing an unaveraged kernel does not supply that argument.

Thus the new fact (3) does not close the conditioning gate. The four-time certificate still needs quantitative original-model lower control of its selfcorrelation variance and of the electric-response pair on the independently fixed numerator-search domain, with the required complete response losses. This does not add root existence or full trajectory completion as prerequisites for B08.2.2.2. Its actual-domain conditioning requirement remains open.

## 4. Exact source pins and verification scope

The proof is an analytic corollary of the existing full physical source map and its physical witness. Equation (6) explicitly evaluates the four original clover leaves; equation (7) is the full Clifford identity. No new finite matrix surrogate or count is used to certify the physical statement. All following pins are at input 201720ebb3bd51c92b7aa53740ef96082a27a7e5; their exact bytes were already checked by the four-time packet's source replay.

1. [Full physical current faithfulness](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_critical_control/signal/sources/full_physical_chi_faithfulness.md). Git blob ee95a1b141c71ea87b3517a13e53c56088ebb60c; SHA-256 e3b314c69a94f438107aa726cf397376010fc1cad520c7f49825f6e467a03c17. Imports the complete source-map isomorphism, exact electric middle expression, smoothing argument and physical test sections.
2. [Full electric Wronskian control](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_critical_control/signal/full_electric_wronskian_control.md). Git blob 139a31fd2e2d88c5f52b09393a306757fc59adee; SHA-256 d2675396204dd1fd382b820fc09691776aa7c02344f1dd0ff1622749f9e3c56b. Imports the separate electric coherent adjoint, original mixed-readout meanings and complete auxiliary spectral controls.
3. [Complete current Wronskian](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_critical_control/signal/sources/physical_current_discrete_wronskian.md). Git blob fea56c07aefea11f69174a4652f3d9c40f340e37; SHA-256 6c87231700ab05dd655cc0944e5f5fae25eef3c21ec7c5818f85927b10db2528. Imports the exact thermal form and its full transition-energy interpretation.
4. [Original physical condition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_critical_control/signal/sources/original_condition.md). Git blob 9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba; SHA-256 14f3a9461664279b81f44b191543be2a2d209ac17ace8fa97be0ba5261a86d1f. Imports the unchanged electric/magnetic definitions, original tau readouts and mass cap.
