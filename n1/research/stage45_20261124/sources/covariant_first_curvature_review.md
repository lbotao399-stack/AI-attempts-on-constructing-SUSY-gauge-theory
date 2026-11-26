# Independent AI review of the covariant first-curvature identity

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, source subagent /root/quartic.
Author reviewed: GPT-6 Astra Pro, compact subagent /root/compact.
Parent: Issue 72. This is an AI review, not external human refereeing.

Reviewed in full:
[covariant_first_curvature_homotopy.md](../compact/covariant_first_curvature_homotopy.md)
and its exact replay program. The complete cover-word filling identity
from the earlier three-curvature note was also checked.

## 1. Cubical and noncommutative identities

The signed interval convention handles both positive and negative
coordinates. In the prism formula, the last-axis face has boundary
sign \((-1)^p\), which cancels the prefactor \((-1)^p\).
Its interval endpoints telescope. The other faces cancel with
the corresponding terms in \(h_{p-1}\partial\).
This proves the full contraction identity in (4), including
the vertex root term and the top-dimensional case.
The number and displacement of the prism cells are bounded
by \(|x|_1\), as stated.

The six-face group formula can be checked before choosing any
representation: expand its plaquette words into the twelve oriented
cube edges. Both ordered products reduce to the same path \(ijk\)
followed by the inverse path \(kji\). Therefore its six-factor
product is exactly the identity. Expansion until the second
selected nonidentity factor gives (7) with fifteen terms and
the complete later suffix.

The linear face sum in that ordering is the negative of the
boundary convention in (1). The note applies the required minus
sign. Taking the anti-Hermitian part divided by \(i\) produces
the six transported matrices (8); its norm does not exceed the
original matrix norm. The two inverse-word expressions each
have coefficient magnitude one half, so the full coefficient
envelope is also unchanged. Their holomorphic continuation
does not conjugate a complex coordinate.

## 2. Fixed-root comparison and support

The two paths to a cube face have total closed length at most
\(2(|x|_1+1)\). The complete sorting identity gives at most
\(2(|x|_1+1)^2\) plaquette choices. In (10) there are two
differences, each multiplying the existing curvature matrix.
Thus one face costs at most
\(4(|x|_1+1)^2\delta^2\).

For all six faces and the fifteen original terms,
\[
24(|x|_1+1)^2+15
 \le64(|x|_1+2)^2.
\]
The derivation is termwise before its norm is taken, so it
proves the claimed exact two-curvature representation.
The complete suffix, both root paths and both marked faces
fit within the generous length
\(64(|x|_1+3)\). Each support is connected to the output
root. No filling area appears in this length charge.

Combining this exact cube identity with the prism chain
gives (12). For an original plaquette at \(y\), there are
at most \(|y|_1\) prism cubes with base distance at most
\(|y|_1\). Hence
\[
64|y|_1(|y|_1+2)^2
 \le64(|y|_1+3)^3,
\]
which proves (13). The fundamental-word Taylor cost
\(e^{3\rho n/2}\), complete support weight, and number of
translated supports meeting a fixed root give precisely
(14) and the factor \(64^2=4096\) in (15).
The fourth-moment bound (16) has the correct exponent
and factorial. These are individual coefficient envelopes
before integration.

## 3. Exact replay and accepted scope

I independently executed:

    python3 -I -B n1/research/stage45_20261124/compact/verify_covariant_homotopy.py

It exited zero. All \(1296\) oriented-cell identities and
all \(64\) full noncommuting cube identities passed.
Every tested three-face product was nonidentity, so the
group replay did not reduce to an abelian or trivial cube
test. These checks verify their finite identities; the
uniform weighted conclusions use the separate proof above.

If two output-rooted cover plaquette formulas have the same
complete free link current, their difference has zero
boundary. Equation (12) therefore gives their exact covariant
difference with two curvature factors. The assumption is an
identity of the complete cover current; equality only on a
selected finite Fourier grid would not supply it.
Periodization retains every winding image afterward.

The lemma is accepted at this linear-curvature identity scope.
It does not identify or control a nonlinear stationary history,
its full inverse or force, the scalar nonlinear output, or
the compact complement. It also does not turn an equality
of summed scalar Hessians into an atomwise scalar remainder.
Those boundaries are explicit in the author's note. No
C15 completion is inferred.
