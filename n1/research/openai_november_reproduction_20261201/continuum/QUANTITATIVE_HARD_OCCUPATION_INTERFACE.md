# A quantitative interface for the hard-occupation virtual selection

The original native AP trace can express exactly which estimates would
transfer a hard-occupation selection rule from a quadratic reference.
This is a conditional interface, not a verified suppression in the
interacting Wilson regulator. The independent bound-state fixture in
this directory shows that at least one of the hypotheses can genuinely
fail when only translation, locality and gauge symmetry are enforced.

Let \(X=e^{-L}\) be the positive physical transfer,
\(\omega(D)=Z^{-1}\operatorname{Tr}(X^ND)\), and \(P\) an exact
external \(L\)-window of width \(w\). Let \(\Pi_0,\Pi_2\) be spectral
projections of an auxiliary self-adjoint reference hard-occupation
number, neither presumed to commute with \(X\). Assume that a bounded
bare scalar component \(H_{\rm pair}\) changes that number by exactly
two, and the mark \(A\) changes it by at most one. Thus
\[
 \Pi_0 H_{\rm pair}=\Pi_0 H_{\rm pair}\Pi_2,\qquad
 \Pi_2 A\Pi_0=0.
\]
The projected virtual transfer becomes a commutator exactly:
\[
 \Pi_0 H_{\rm pair} f(L) A \Pi_0
   =\Pi_0 H_{\rm pair}[\Pi_2,f(L)]A\Pi_0 .
 \tag{1}
\]
In the interacting theory a gauge-field-dependent choice of reference
fermion modes may spoil the two grade hypotheses; they must be checked
for the proposed mark and scalar. A fixed quadratic Fock reference
makes the one-mark degree hypothesis automatic for the literal linear
gluino factor, but does not enforce the energy comparison.

Quantify the true thermal exterior leakage by
\(\delta_P=[\omega(P(1-\Pi_0)P)]^{1/2}\), and put \(p_P=\omega(P)\).
For a bounded reader \(J\), the normalized two-arc pairing, \(a+b=N\),
satisfies
\[
\begin{split}
 \left|Z^{-1}\operatorname{Tr}
     (X^a P H_{\rm pair} f(L) A P X^b PJP)\right|
 \le &\ e^{Nw/2}\|PJP\|\,\|H_{\rm pair}\|\,\|A\|\\[-2pt]
 &{}\times\left[
    p_P\|[\Pi_2,f(L)]\|+
    2\delta_P\sqrt{p_P}\,\|f\|_\infty
               \right].
\end{split}\tag{2}
\]
To prove it, write the outside heat as one normalized half-period
factor on either side of the sandwiched mark, and conjugate the
reader by the remaining powers inside \(P\). Its norm costs at most
\(e^{Nw/2}\). The trace-class norm of the sandwiched mark is bounded
by Hilbert–Schmidt products. Replacing \(D=H_{\rm pair} f(L)A\)
by \(\Pi_0D\Pi_0\) incurs the two terms from
\(D-\Pi_0D\Pi_0=(1-\Pi_0)D+\Pi_0D(1-\Pi_0)\):
the corresponding Hilbert–Schmidt factors are \(\delta_P\) or
at most \(\sqrt{p_P}\). On the retained part use (1).
The same argument applies to the adjoint term and to bounded
outside energy-window multipliers placed next to \(P\).
Neither a vacuum-state replacement nor a divisor by an
independent partition is used.

For a smooth plateau filter with \(\widehat{f'}\in L^1\), under
the bounded form-commutator assumption \([\Pi_2,L]\) one has
\(\|[\Pi_2,f(L)]\|\le C\|\widehat{f'}\|_1\|[\Pi_2,L]\|\).
This follows by Fourier synthesis using
\((e^{itL}-1)/(it)\) and
\(\|[\Pi_2,e^{itL}]\|\le |t|\|[\Pi_2,L]\|\),
first for spectral cutoffs and then by bounded convergence of
the commutator forms. Bounded plateau terms with different
limits at the two ends are allowed; the constant part commutes.
For a sharp filter one can instead use the off-block norm
\(\|\Pi_2 f(L)(1-\Pi_2)\|\) directly in (2), without asserting a
sharp Fourier multiplier estimate.

Any remaining scalar \(H_{\rm rem}\) not obeying the hard pair
grade must be estimated separately. If the internal support \(Q\)
of \(f\) is at true spectral distance at least \(d\) from \(P\),
then entrywise
\[
 \omega(PH_{\rm rem}QH_{\rm rem}^*P)
 \le d^{-2}\omega(P[L,H_{\rm rem}]Q[L,H_{\rm rem}]^*P).
 \tag{3}
\]
The factor \(d^{-2}\) is just the squared difference of the exact
two energies. For the \(H_{\rm rem}\) part of the left side of
(2), half-period Hilbert–Schmidt Cauchy–Schwarz gives its absolute
bound by
\[
 e^{Nw/2}\|PJP\|\,\|f\|_\infty\,d^{-1}
 \sqrt{\omega(P[L,H_{\rm rem}]Q[L,H_{\rm rem}]^*P)
       \,\omega(PA^*QAP)} .
\]
The spectral weights in both factors are from the original AP
state. A quantitative application still needs low-external
thermal leakage, far-filter occupation leakage, and commutator
bounds for diagonal and soft scalar pieces at the original
current scale. No such bounds are supplied by the free excitation
counting or by gauge symmetry.
