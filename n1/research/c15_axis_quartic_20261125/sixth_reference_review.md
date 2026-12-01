# Independent AI review: sixth-order obstruction after the quartic repair

Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro, separate agent
`quartic_reference_review`. Date: 24 November 2026 (America/Los_Angeles).
Task: Issue #68; Wilson–Majorana route, bounded C15 consequence.
The compact reference is Section 5 of PR #71 at
`55abb55d3b08115154a567aa79415c8a65211490`. Actual minimized sixth coefficients
are separately reviewed inputs from `sixth_order_review.md`; their scalar
certificate has Git blob `9ee067c975b7f4c2fd5e97a4d039225240c37385` and
their complete-link certificate has Git blob
`fb4806ce3c8d0b8573294fb56df47455c0d790da`.

**Decision:** the new sixth-order mismatch and the stronger arbitrary
single-plaquette-tail obstruction are correct for every fixed allowed
`ell>=1/c`. No coupling-dependent-ell assertion is made. This is AI review,
not external human refereeing or formal verification; it awards no points.

## Exact compact scaling

On either test profile, all terminal links and curvature matrices commute.
Every actual connecting transport, including each winding, therefore acts
trivially by conjugation on the curvature. All other plaquette orientations
have zero curvature. The directional filter is the stated axis filter,
and the orthogonal in-plane filter is the identity.

Moreover, the orthogonal contribution to `Delta S_1` cancels its overlap
subtraction exactly at every amplitude, not just at fourth order:

\[
P_1(f,f)+\frac{f^4}{24}-\frac{f^4}{32}
-\frac{1-81^{-1}}{96}f^4=0.
\]

Here the normalized trace of each matrix monomial equals the displayed
scalar monomial because all four factors are multiples of the same Pauli
matrix. Every surviving correction is homogeneous of degree four in the
damped curvature.

For `y=(1,-1)`, the two fluxes are `(-2,2)`. The old reference is exactly

\[
S_1^+(t)=\frac{108}{119}\sin^2t+4(1-\cos t)^2.
\]

Its quartic coefficient is `83/119`, and its sixth coefficient is
`-451/3570`. The damped curvature is its linear curvature multiplied by

\[
\frac{\sin t}{t(1+4\ell\sin^2t)}.
\]

The correction is thus exactly

\[
\Delta S_1(t)=-\frac{142714816}{200533921}
\left(\frac{\sin t}{1+4\ell\sin^2t}\right)^4.
\]

Its sixth coefficient is `-16*(ell+1/24)` times its fourth coefficient.
The repaired reference consequently has sixth coefficient

\[
[t^6](S_1^++\Delta S_1)
=\frac{2283437056}{200533921}\ell
+\frac{698096537}{2005339210}.
\]

The actual minimum has the separately reviewed coefficient

\[
[t^6]A_1=\frac{39747622863}{3379315417784390}.
\]

For `ell>=1`, the reference-minus-actual sixth difference is at least

\[
\frac{3965590897309056}{337931541778439}>0.
\]

The positivity construction requires `ell>=1/c>1`, so this proves the
mismatch for every allowed fixed damping parameter. A finite-amplitude
identity between this reference and the full classical action cannot hold
on any neighborhood of identity.

## Stronger obstruction with arbitrary single-plaquette tails

For the unscaled three-site profile `y=(1,-1/2,-1/2)`, the nonzero fluxes
are `-3/2` and `3/2`, with filter eigenvalue `9/32`. Direct expansion gives

\[
[t^4]\Delta S_1=-\frac{27353133}{134217728},\qquad
[t^6]S_1^+=-\frac{1701}{81920},
\]

\[
[t^6](S_1^++\Delta S_1)
=\frac{246178197}{134217728}\ell
+\frac{298820259}{5368709120},
\qquad
[t^6]A_1=-\frac{10905981723}{175921860444160}.
\]

The damping factor now replaces `t` by `3*t/4` and divides the curvature
amplitude by `3/4`. The exact script checks this scaling separately rather
than rescaling the two-site arithmetic.

Use the two period-six profiles already present in PR #71:

\[
\frac12(1,-1,1,-1,1,-1),\qquad
\frac23(1,-1/2,-1/2,1,-1/2,-1/2).
\]

The first has six nonzero fluxes of magnitude one; the second has four.
Subtract the identity evaluation, divide by the respective nonzero count
and common transverse multiplicity, and subtract the second result from
the first. Every arbitrary single-plaquette class function cancels exactly,
even if its coefficients depend on the coupling. The two signs are
conjugate in SU(2). Site-dependent versions cancel after averaging each
profile over translations, as in the previous quartic argument.

For this normalized difference, denote the exact classical evaluation by
`A(t)` and the repaired reference evaluation by `R(t)`, as in Section 4 of
PR #71. Both have quadratic coefficient

\[
-\frac{207}{7616}\ne0,
\]

and their quartic coefficients agree. Their sixth difference is exactly

\[
[t^6](A-R)
=-\frac{7104764066755}{841100226985984}\ell
-\frac{2745244749468437684880229}
        {10032110808596950000418684928}<0
\qquad(\ell\ge0).
\]

Thus `A(t)/R(t)` is not constant near zero for every fixed allowed `ell`.
An arbitrary common stiffness and arbitrary single-plaquette class-function
tail cannot match the nonlinear classical action on this fixed chart.
Indeed the same first-step finite-volume Laplace limit used in PR #71
would force `g^2*s(g)` to converge to `A(t)/R(t)` at every fixed sufficiently
small positive `t` if the residual logarithm were bounded uniformly.
Two amplitudes with different ratios contradict that requirement.

The period-six profiles can be used on a torus whose every period is
divisible by three. Repetition only multiplies both evaluations and the
nonzero counts. The obstruction therefore occurs on compatible retained
lattices; it is not an artifact of using a terminal period two or three
that prevents a subsequent step.

## Verification and exact scope

Command actually run, under SymPy 1.14.0:

```sh
python3 -I -B verify_sixth_reference.py
```

The command passed. Its output is `sixth_reference_certificate.json`.
The script computes the compact correction from `P_1`, both directional
terms and the overlap subtraction; it then expands the exact trigonometric
and damping functions. It independently checks every displayed rational
number and both normalized profile scalings. The actual minimized sixth
coefficients are explicitly identified external inputs already checked by
the other independent reviewer.

This rules out the stated fixed-ell quartic-reference family, even after
the specified arbitrary single-plaquette tails and common stiffness are
added. It does not rule out further nonlocal sixth-order or full nonlinear
matching, a coupling-dependent damping parameter, or a method that controls
the full scalar mismatch without a uniform residual supremum. No physical
mode is omitted, and the physical compensator remains exact. Critical
source normalization and every C15 next-input condition remain open.
