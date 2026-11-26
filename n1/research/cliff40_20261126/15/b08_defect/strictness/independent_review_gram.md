# Independent internal AI review: physical determinant-defect Gram bound

**Reviewer:** ChatGPT, GPT-6 Astra Pro, `/root/b08_determinant_signal`.  
**Author reviewed:** ChatGPT, GPT-6 Astra Pro, coordinating `/root`.  
**Human operator:** Li Botao.  
**Date:** 26 November 2026.  
**Decision:** accept the stated finite-regulator inequality, original-current reduction, scalar-shift identities and bounded scope. B08 remains open; accepted Wilson score remains 40.

This is an internal AI review, not external human refereeing or formal verification. The reviewer authored the companion complete-defect source theorem. This receipt independently reviews the new Gram application; the companion theorem itself has the coordinating agent's separate review.

## Frozen files reviewed

| File relative to `b08-defect-20261126/` | SHA-256 |
|---|---|
| `gram/physical_defect_gram.md` | `e3f5ea95c864230a93e5336ddec797093fe4ee014ba8bddcee935d6c0b14e61f` |
| `gram/verify_physical_defect_gram.py` | `80ecd0c3cadad45d108ca5367d6f36147af4ba667e9c2abdafe25ab585065c0a` |
| `gram/physical_defect_gram_certificate.json` | `e7dd4d548923f554d2cf53b575b44ff60144f039070972a9cfe0675361801c93` |
| `gram/source_registry.json` | `327760973e2f79c3fee1a7e68bc9db110158f3d313207bece960d76eac6f7812` |
| `strictness/full_ward_defect_adjoint.md` | `0a70368bc93f471edb4008fb0e7c5e5dc9ca6a91ecf35eff6c0e11fc9f5702e2` |

I read the final proof, the complete verifier, its immutable source registry and the original current/source conventions used by the companion. My independent read-only invocation of `verify_physical_defect_gram.py --check` passed all **176 exact checks**. The replay retained every one of the **128 auxiliary thermal states** and all **13,440 nonzero current matrix entries**. Its full output is retained in `gram_independent_check.json` beside this review.

## 1. Actual source interface and the Gram signs

The original complete current and supercurrent have opposite coherent-adjoint signs. Embedding the current into four steps and taking the actual centered difference of the supercurrent produces two source columns with the same adjoint. I checked both placements in

\[
T_\chi^{(4)}=T T_\chi^{(2)}T,
\qquad
T_{\partial_0^cS_0}^{(4)}
=\frac12(T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2).
\]

The forward source occupies the later two-step mark, which fixes the commutator sign. The full graded trace has the external minus from reversing the two odd source factors. Replacing the probe by its coherent adjoint then gives precisely the unfolded readouts

\[
\ell_1(\mathcal G^{\Phi,\chi})=\langle\chi,\gamma_0\Phi\rangle_t,
\qquad
\ell_2(\mathcal G^{\Phi,\chi})=\langle\chi,\Phi\rangle_t.
\]

In particular the positive matrix has **plus** \(c_1\) and \(s_1\) in its off-diagonal entries. The minus in the earlier folded spectral coefficient does not change these unfolded Hilbert-form signs. The middle column is the original Clifford operation on the whole spinor, not a removal of any spinor position.

The common domain \(5\le t\le N-5\) keeps all four-step marks disjoint and all transfer exponents nonnegative. At the original time it is satisfied by \(3\mid N\), \(N\ge15\). The canonical partition and source normalization are retained. The actual-model positivity argument uses the full physical Hilbert space, not the auxiliary fixture.

## 2. The determinant inequality is algebraically exact without dividing by a current

I independently expanded the displayed three-by-three Gram determinant. Multiplying it by \(c_2\ge0\) gives exactly

\[
\begin{aligned}
&(c_2^2-c_1^2)
\left[c_2\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})-s_2^2\right]
-(c_1s_2-c_2s_1)^2\\
&=c_2\det\begin{pmatrix}
c_2&c_1&s_2\\
c_1&c_2&s_1\\
s_2&s_1&\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})
\end{pmatrix}\ge0.
\end{aligned}
\]

No division by \(c_2\), by the determinant, or by the current Wronskian occurs. The zero-current case is handled correctly by positive semidefiniteness. The original mixed Ward equations cancel the explicit mass in
\(c_1b_2-c_2b_1=-c_1s_2+c_2s_1\).
Therefore the core bound for the original determinant defect follows from the original current marks and the mixed Ward identity alone. It does not depend on substituting the cubic \(B_0\) polynomial by a lower-degree field polynomial.

The stated sufficient interval is also correct: if the positive squared bound is at most one quarter of the squared strictly positive current expression, then the determinant lies between one quarter and three quarters of that unsquared current expression. The proof explicitly leaves both the required strictness and the smallness estimate unproved. It does not turn this sufficient comparison into a new acceptance criterion.

## 3. Both centered time differences and the supercurrent sign

The four terms obtained by differentiating at both source positions have separations
\(t,t+2,t-2,t\), with coefficients \(+1,-1,-1,+1\), divided by four. The resulting sign is therefore

\[
\mathcal G^{\partial_0^cS_0,\partial_0^cS_0}(t)
=-\frac14\left[
\mathcal G^{S_0,S_0}(t+2)-2\mathcal G^{S_0,S_0}(t)
+\mathcal G^{S_0,S_0}(t-2)\right].
\]

The antiperiodic continuation at a probe time \(-1\) is retained. The simultaneous translations do not interchange the source order. At the safe domain, the shortest resulting source separation is three, so the original two-step clovers remain disjoint.

The final proof also correctly strengthens the sign statement for the supercurrent itself:
\(\ell_2(\mathcal G^{S_0,S_0})\le0\), because its coherent adjoint has the opposite sign. The **negative** second centered difference is the positive divergence norm. A positive second difference here would be a sign error.

## 4. Independent two-variation check of the fully integrated defect selfcorrelation

There is a separate direct check of the selfcorrelation identity in the original complete Ward functional. Spatially average the point probe first, keeping the exact factor \(1/N^3\), so the two sources are spatial sums. The spatial divergence then vanishes exactly in each Ward variation.

First apply the center-supported Ward variation at time \(t\), with the entire original \(B_0\) source at zero as spectator. Its support is disjoint at the admitted domain, including all point-split gluinos and translated clovers. Thus its complete Ward contact is zero and

\[
\left\langle
\bigl(B_0+\partial_0^cS_0+m\chi\bigr)_t
B_{0,0}^{T}\right\rangle=0.
\]

Next apply the Ward variation at zero with the entire distant odd source
\((\partial_0^cS_0+m\chi)_t\) as spectator. Its Ward contact is again zero. The functional initially places the insertion at zero first; reversing these two odd factors multiplies both sides by the same minus sign. Therefore

\[
\left\langle
\bigl(\partial_0^cS_0+m\chi\bigr)_t
\bigl(B_0+\partial_0^cS_0+m\chi\bigr)_0^{T}
\right\rangle=0.
\]

Combining the two exact identities gives the fully integrated matrix equality

\[
\mathcal G^{B_0,B_0}
=\mathcal G^{\partial_0^cS_0+m\chi,\partial_0^cS_0+m\chi}.
\]

Both mixed terms are present. Applying \(\ell_2\), and using the original reality of \(s_2\), yields

\[
\ell_2(\mathcal G^{B_0,B_0})
=\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})
+2ms_2+m^2c_2.
\]

Together with \(b_2=-s_2-mc_2\), this gives the mass-independent Gram bracket exactly. This argument retains the complete cubic and six-gluino source terms; it uses the full Ward functional, whose allowed spectators have arbitrary finite degree. It is not a coincident-source substitution, a conditional coarse-field identity, or an assertion about an unphysical gauge-fixed boundary kernel. It independently corroborates the correlation consequence of the stronger physical strip operator identity used in the companion.

## 5. Counterterm shifts, responses and complete integration

The scalar-shift identity retains both mixed terms in the source norm. It holds for every real \(\mu^0\), including a parameter-dependent one, without dividing by \(c_2\) or choosing a source direction by optimization. The first, second and mixed parameter derivatives of this equality therefore agree identically; derivatives of \(\mu^0\) cancel. This removes only the explicit additive source component. It does not remove the interacting mass/coupling dependence of the thermal state or bound the remaining responses.

The proof correctly refuses to differentiate the value inequality to obtain a slope bound. The original fixed-coupling condition and the alternative fixed-output coordinate direction remain distinct. No additional full-C15 prerequisite is imposed.

The squared inequality has degree four in normalized amplitudes, hence the same fourth power of the common physical partition on both sides after conversion to raw amplitudes. Its unsquared determinant form has degree two. The proof now states explicitly that each quadratic amplitude product uses two independent integrations and that expansion of the squared inequality uses four independent copies. No pointwise coarse determinant replaces these fully integrated quantities. No quantitative physical-partition lower bound is added.

The stated powers of \(N\) are conditional bookkeeping, not an interacting scaling theorem. Positivity does not establish the required signal-scale smallness, the relative mass/coupling response, endpoint signs or trajectory-domain control.

## 6. Exact replay and fixture scope

I read the optimized arithmetic rather than relying only on its output. The Gaussian-rational real and imaginary parts are accumulated with exact `Fraction` arithmetic; no precision cutoff or floating-point decision occurs. Caching the Kronecker entries and thermal weights does not discard any source entry or thermal state.

The auxiliary fixture retains all six complex fermion modes, all 64 occupation states, both states of its auxiliary gauge algebra, all four spinor entries, all three colors and all six clover planes. Its complete even dressing retains nonzero three-occupation-bit source transitions. It checks the exact odd-order trace/readout dictionary, the source padding, both centered time differences, supercurrent nonpositivity, positive Gram minors and scalar mass cancellation. The fixture does not prove the interacting Wilson source identity or a uniform signal estimate; those claims are separately analytic and scoped as stated.

**Final disposition:** accepted with no remaining correction to the frozen Gram component. The actual new result is the complete physical determinant-defect bound and its original-current, explicit-mass-independent form. B08 remains open and the accepted Wilson score remains 40.
