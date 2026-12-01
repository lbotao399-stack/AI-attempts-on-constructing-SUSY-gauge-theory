# The virtual high band survives the joined symmetric contact

This is a structural finite-transfer test, not a counterexample to
the Wilson–Majorana Ward identity. It shows why the original last
estimate must use source-specific information in addition to grading,
reflection, bounded scalar moments, and the exact transport identity.

## Low-external, high-virtual block

Let \(P\) be an energy-band projector and \(Q=1-P\). For a literal
single-slot mark of the transport result, write \(D=[B,A]\) for
the symmetric high-contact plus bulk correction in relative
coordinates. Then
\[
 PDP=[PBP,PAP]+PBQAP-PAQBP.
\]
When \(H_{\rm hi}\) vanishes on \(P\)-to-\(P\), the first term is
zero. If \(A=A^\dagger\), \(B=-B^\dagger\), putting
\(K=PBQAP\) gives \(PDP=K+K^\dagger\), not \(K-K^\dagger\).
If the scalar is even and the source odd, \(K\) and \(K^\dagger\)
are both odd. Thus parity does not remove the correction at low
external energy, and the thermal collars do not heat the virtual
internal index in this block. The Ward-specific question is whether
the actual projected sandwich, including the retained explicit
mark derivative and the other literal contact blocks, is
sufficiently small in the **original current-normalized pairing**.

## An exactly joined four-state test

Use two energy levels and two parity sectors. On the energy factor
set \(P=|0\rangle\langle0|\), \(Q=1-P\), and
\[
 E=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
 X_0=P+rQ,\quad 0<r<1 .
\]
On the parity factor use the grading \(Z_f=\operatorname{diag}(1,-1)\)
and flip \(F=\begin{pmatrix}0&1\\1&0\end{pmatrix}\). Take
\[
 X=X_0\otimes I,\qquad H_0=(I+E)\otimes I,\qquad
 A=(E+\epsilon P)\otimes F,\qquad \epsilon\in\mathbb R.
\]
Here \(X\) is positive and even; \(H_0\) is even and is twice an
orthogonal projection; \(A\) is odd and self-adjoint. All matrices
are real. Use the literal analytic family
\[
 X(s)=X^{1/2}e^{sH_0}X^{1/2},\qquad
 S(s)=X^{1/2}e^{sH_0/2} A e^{sH_0/2}X^{1/2}.
\]
In particular \(S'(0)=X^{1/2}\{H_0,A\}X^{1/2}/2\); no arbitrary
relative derivative or missing source contact is used. For
\(a,b\ge0\), \(a+b=N-2\), use the ordinary AP thermal trace
\[
 \mathcal C(s)=\frac{\operatorname{Tr}\bigl(X(s)^a S(s)
                   X(s)^b S(s)\bigr)}{\operatorname{Tr}(X(s)^N)} .
\]
This includes both unmarked arcs, both symmetric marked contacts,
and differentiation of the true normalization. At \(a=b\)
the numerator is a positive squared Hilbert–Schmidt norm with
adjoint reflection, so the test also holds in that special joined
positive channel, not just for an indefinite cross pairing.

The identity part of \(H_0\) multiplies each factor by \(e^s\)
and cancels exactly in \(\mathcal C\). The centered scalar
\(H=E\otimes I\) is purely high transfer gap at any cutoff below
\(\log(1/r)\). Its vacuum derivative is zero by \(\operatorname{Tr}(X^N H)=0\).
The transport formula has
\(B=(\kappa/2)J\otimes I\), where \(\kappa=(1+r)/(1-r)\).
The joined correction is therefore
\[
 D=[B,A]
   =\kappa\left(P-Q-\frac{\epsilon}{2}E\right)\otimes F .
\]
In particular \(PDP=\kappa P\otimes F\). Evaluating the trace,
independently place \(D\) on each marked row:
\[
 \mathcal C(0)=
 \frac{\epsilon^2+r^{a+1}+r^{b+1}}{1+r^N},\qquad
 \mathcal C'(0)=
 \frac{\kappa\epsilon\bigl(2-r^{a+1}-r^{b+1}\bigr)}{1+r^N}.
\]
The \(2\kappa\epsilon\) contribution uses two low external indices
and an internal high index in \([B,A]\). Its reflected copy at
the other mark adds rather than cancels. The remaining two terms
are the externally high oriented contributions and do decay
when both original arcs have a macroscopic length. For fixed
\(r\) and a fixed nonzero \(\epsilon\) the scaled physical gap
is \(N\log(1/r)\), the centered scalar has norm one, and
\(\mathcal C'(0)\to2\kappa\epsilon\) along macroscopic arcs.
All scalar moments in the original normalized trace are bounded.
The derivative can have either sign. Taking \(\epsilon=1/N\)
makes the derivative divided by the original \(\mathcal C(0)\)
grow linearly in \(N\), even though both individual marks have
bounded operator norm.

The diagnostic is exact at finite cutoff and isolates a mechanism,
not its realization in the interacting model. It neither rules out
cancellations using the original Wilson spin/color structure and
explicit force contacts nor supplies a mass bracket, determinant
margin, or proof-gate closure.

## The same mechanism on the exact Gauss-projected Wilson kinetic cycle

The two-level spectrum is unnecessary. Use the physical class-function
space and transfer \(T\chi_d=t_d\chi_d\) of the four-link pure Wilson
kinetic cycle in ONE_SIDED_ELECTRIC_ENERGY_GAP.md, and append an inert
two-dimensional parity factor. Put \(X=T\otimes I\),
\(H_0=(2I+W)\otimes I\), and \(A=(W+\epsilon I)\otimes F\), where
\(W\) is multiplication by the fundamental character. Thus \(H_0\)
is positive and bounded by \(4I\), and \(A\) is bounded and odd.
Use exactly the same analytic \(X(s),S(s),\mathcal C(s)\) as above.
The matter factor is only a grading in this test: this deformation
is not the Wilson–Majorana mass variation.

In the character basis \(W_{d,d+1}=W_{d+1,d}=1\), with no diagonal
entries. Let \(r_d=t_{d+1}/t_d\) and
\(\kappa_d=(1+r_d)/(1-r_d)\), with \(\kappa_0=0\).
The log-concavity given in the kinetic-cycle packet implies
\(0<r_d\le r_1<1\), and hence \(1<\kappa_d\le\kappa_1\).
All nonzero scalar entries are in the high part whenever the
unscaled cutoff's plateau begins below \(-\log r_1\).
The relative transport generator has \(B_{d,d+1}=\kappa_d/2\)
and \(B_{d+1,d}=-\kappa_d/2\); it is bounded as a nearest-neighbor
weighted shift at each \(\beta\). Its joined commutator \(D\)
has diagonal \(\kappa_d-\kappa_{d-1}\) times \(F\), and its only
possible off-diagonal entries are next-nearest-neighbor shifts.
Therefore only the diagonal meets \(A\) in the trace:
\[
 \mathcal C'(0)
  =2\epsilon\,\frac{\sum_{d\ge1}t_d^N(\kappa_d-\kappa_{d-1})}
                      {\sum_{d\ge1}t_d^N}
  =2\epsilon\,\frac{\sum_{d\ge1}\kappa_d(t_d^N-t_{d+1}^N)}
                      {\sum_{d\ge1}t_d^N}.
\]
The formula does not depend on the placement of the two genuine
arcs. The identity part of \(H_0\) again cancels from the original
normalized derivative. Since \(T\) is trace class, every literal
heated slot \(X^{1/2} M X^{1/2}\) for \(M\) bounded is trace class;
bounded generator and trace-norm products justify differentiation,
telescoping and the sums. This expression has the strict sign of
\(\epsilon\), unless \(\epsilon=0\).

For \(\beta=4\log N\), the kinetic donor gives
\(r_1=1-6/\beta+O(\beta^{-2})\), hence
\(\kappa_1/\beta\to1/3\) and \(q=r_1^N\to0\).
Since \(\sum t_d^N/t_1^N\) lies between \(1\) and \(1/(1-q)\),
the weighted average in the last display lies between
\(\kappa_1(1-q)^2\) and \(\kappa_1\).
Consequently \(\mathcal C'(0)/\beta\to 2\epsilon/3\).
All thermal scaled Casimir moments at the unperturbed transfer
are bounded by the original kinetic example, and the physical
gap \(N(-\log r_1)\) remains above any fixed \(K\log N\)
cutoff. The absence of damping here is internal to the full
joined derivative, with an exact flat Gauss projection, not a
failure to apply both external collars.

This is again a scope test. The pertinent interacting question
remains the original low-external/off-resonant virtual marked
sandwich with the actual gluino hole-number derivative, full
explicit contact, and original \(\Delta\) or \(W\) normalization.
