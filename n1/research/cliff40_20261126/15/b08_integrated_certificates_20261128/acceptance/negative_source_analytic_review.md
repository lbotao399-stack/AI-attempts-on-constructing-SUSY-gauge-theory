# Independent review of complete source winding bounds

Human operator: Li Botao. Author of the reviewed main result: ChatGPT,
GPT-6 Astra Pro, `/root`. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/acceptance_audit`. Issue 149, `cliff40-15`, Wilson–Majorana B08.3.
Input commit: `e06af0b4708af246e463acf8083d2d8bc79492e5`.
This is an internal AI review, not an external or proof-kernel review.

Reviewed file:
`../negative_source/complete_source_spin_comparison.md`.
The frozen bytes and completed checker replay are recorded in
`negative_source_review_receipt.json`.

**Analytic decision: accept equations (2)–(11) and (14)–(17) at their
stated pointwise full-field scope.** Equations (12)–(13) are the mass
response extension to which this reviewer contributed; their independent
acceptance is explicitly excluded from this review and assigned to a
different nonauthor reviewer.

## 1. Complete source norm and normalization

The imported determinant identity is the complete weighted sum over
all original source subsets. Together with the proved full negative
endpoint singular bound, it gives

\[
\det\!\left[I+t^2(D_W^\dagger D_W)^{-1}\right]^{1/4}
\le(1+4320^2t^2)^{3N^4}.
\]

The power is exactly \((12N^4)/4\), not a reduced color or spin count.
At \(t\le1/(4320N^2)\), the logarithm is bounded by
\(3N^4\cdot N^{-4}=3\). The source coefficient conventions and source
radius remain raw-coordinate conventions. The norm identity is imported,
not presented as a new calculation of every Pfaffian coefficient here.

At every comparison spin structure the negative-gap proof is unchanged:
the seam signs commute, are scalar, and cancel in elementary plaquette
commutators. The full upper operator bound is eight at the stated
negative mass. Thus the lower and upper bounds used in equation (3)
hold for all sixteen full matrices on the same gauge field.

## 2. Logarithm series, winding and exact constants

I verified the scalar factorization behind (8). With the author's
auxiliary a,b,r, the identity is

\[
\frac{(a+b)^2}{4}(1+2r\cos\theta+r^2)
=\frac{a^2+b^2}{2}+\frac{b^2-a^2}{2}\cos\theta.
\]

The two conjugate logarithm series therefore give the stated coefficient
2 and alternating sign. Their convergence is absolute and uniform on
the full spectral interval, which justifies functional calculus and
the full trace. The source-weight terms in the normalized polynomial
argument cancel exactly: \(2t^2-t^2-t^2=0\). Its only dependence on
spin structure is through the original full Wilson square.

The strengthened stencil, suggested by `/root/integrated_tuning`, is
valid. In the full Wilson square, two forward hops along the same
direction carry \((I+\gamma_\mu)(I-\gamma_\mu)=0\); the two backward
hops carry the opposite zero product. This cancellation holds before
any gauge integration and with arbitrary endpoint link factors.
Every remaining factor changes each lifted lattice coordinate by
at most one. Consequently a degree-k polynomial term in the square
changes every lifted coordinate by at most k. A closed path cannot
wind if k<N. The path may cross a seam repeatedly, but its net sign
is one. No commuting gauge products, flat connection or missing
wrapping variables are used.

The omitted series consequently starts at N, for odd as well as
even N. Each complete trace difference is bounded
by \(24N^4\). Multiplication by the coefficient 2 and the logarithmic
norm factor one quarter gives \(12N^4\), exactly as in (10).

The uniform source-weight constants follow from

\[
r\le\frac{34559}{34561},\qquad
\frac{12}{1-34559/34561}=207366.
\]

The factor N in the tail denominator leaves the full coefficient
\(207366N^3(34559/34561)^N\), exactly as stated in the strengthened
proof. The complete displacement property and both zero Clifford
products were checked in the independent word-algebra script.
The full comparison is therefore valid for every finite t\ge0.
At t=0 it compares Pfaffian magnitudes. It cannot compare Pfaffian
signs or individual coefficient phases.

## 3. Inverse series and one-link response

The exact identity (11) follows from the Poisson series and

\[
\frac{(a+b)^2}{4}(1-r^2)=ab.
\]

Its tail starting at degree L has norm at most
\(2r^L/[ab(1-r)]\). The logarithmic derivative (14) follows by
differentiating the determinant under its complete trace. It does not
differentiate inequality (6), and no commutation of the inverse with
the link derivative is needed.

The actual original link derivative contains both directed hops.
Their disjoint endpoint blocks have the two complete spin factors and
the original rank-two adjoint generator. Its norm is at most one,
rank at most eight, and hence nuclear norm at most eight. This is a
bound on an insertion in the full matrix; it deletes no state from
the inverse or source space.

A term in \(D_W^\dagger X_{(e,a)}D_W\) also has each lifted coordinate
displacement at most one: the same-direction double hops have the
same zero spin product even when one of their gauge factors is
differentiated. The polynomial trace therefore has each displacement
at most k+1. Low-degree traces agree as complete functions of the
gauge links, so their original left-link derivatives agree too.
The tail starts at N−1. Applying the nuclear bound to each of the two
tails gives the exact coefficient

\[
\frac{128}{ab(1-r)}
\le8\cdot4320\cdot34561=1194428160.
\]

There is no volume factor in this estimate, because the differentiated
link operator has rank at most eight. The complete inverse remains
on all \(12N^4\) coordinates. The argument also applies to a seam
link: differentiation does not change a closed path's seam-sign parity.

The mass-response extension uses a full trace instead of a rank-eight
insertion. I checked its formula during the collaboration, but because
I supplied that extension, its independent analytic acceptance must
come from the separate review identified by the author.

## 4. Conditional currents and the original signed partition

Equation (17) uses the complete current and probe row norms from the
published positive-mass transport proof and the new negative-endpoint
inverse bound. The product of row factors and original full spin trace
is \(12\cdot12\cdot4=576\), with the timeslice factor \(N^{3/2}\).
The centered derivative uses minimum distance N/3−1 and retains both
times and every clover leaf. This operator estimate does not import
positive-mass gauge positivity.

The restricted norm integral in (16) is divided by the original signed
partition. The resulting absolute-Pfaffian ratio is retained explicitly.
For two independent histories it appears squared, with factor e^6.
Neither the ratio nor its square is set equal to a probability. No
conditional-field Ward identity is substituted for the fully integrated
identity, and the cubic Ward insertion remains in the physical problem.

The gap is open as an operator property, so link or mass derivatives
are legitimate even at a field on the boundary of the stated closed
plaquette inequality. The proof differentiates the smooth complete
norm, not an indicator of that subset; no boundary derivative has been
silently omitted from an integrated statement.

## 5. Scope decision

The admitted claims are complete pointwise conditioning and winding
response estimates at the original negative endpoint. They give no
orientation of the full physical numerator. Comparing positive source
norms cannot determine signs on disconnected low-curvature components
or control the complementary original signed integral.

This theorem proves useful new estimates but does not close any of
B08.3.3, B08.3.4 or B08.3.5. It also supplies neither a compatible
critical trajectory nor the later physical source identification.
The accepted completion-score increment from this theorem is zero.
