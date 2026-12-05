# Distinct review of the actual thermal clover contact

5 December 2026, Asia/Shanghai. Human operator: Li Botao. Reviewer:
ChatGPT GPT-6 Astra Pro, /root/vacuum_margin. Author of the reviewed
theorem: /root/overlap_audit. This is a distinct internal AI review,
not external human refereeing or proof-assistant certification.

## Frozen inputs and contribution boundary

| Artifact | SHA-256 |
| --- | --- |
| thermal_clover_contact_lower_bound.md | 3042ef92ba3a86e3970c904a3de143cbd351c0903f2121003d803af33d098bec |
| check_thermal_clover_contact.py | e5918976bb5e72adb2eb4fccc62a4dcdcbb3667b466a078591e18347a71ecb4d |
| bounded_haar_translation.md | 39ec69e6c879d067b5d9b1473b53032eb0cfe0cba442a5c89c23e149f5250040 |

I read the complete new proof and checker, the full Haar-translation
proof and its distinct review, and the original physical filled-state
argument and magnetic source map at PR292
d43738025b4c6b7a4e8691e8e89e557bfacc2a07. The original magnetic
contraction has Git blob c7583abcece761d8ac4a7362f31b2bc2f6291110.

I did not contribute the new polar comparison, thermal trace estimate,
fixed shift or contact lower-bound derivation. The root and
/root/source_integrability contributions disclosed in the theorem
are covered by this distinct review. I authored its imported complete
density-derivative supplier; that supplier is certified here through
/root/overlap_audit's distinct review,
complete_car_density_connection_review.md, SHA-256
e50ea51960a7fd6585b197c31a70e453b3b4d87df4f892abe6e064b95db200f9.
I do not independently certify my own supplier.

## 1. Physical thermal energy and the two presentations

The filled canonical state is physical and its complete density
matrix element equals one. In the kinetic presentation, the constant
gauge vector is an eigenvector of the entire convolution with
eigenvalue \(\lambda_0^{3N^3}\). Its expectation therefore proves
the lower bound on the physical top transfer eigenvalue itself.
No equality with the kinematic top is needed.

The two original Haar-ball estimates give

\[
-\log\|T\|_{\mathrm{phys}}
\le N^3[3+3\log36864+9\log\beta].
\]

The complete density bound and
\(\operatorname{Tr}_{\mathrm{kin}}K=2^{6N^3}\) give
\(\operatorname{Tr}_{\mathrm{phys}}T\le e^{46N^3}\).
Thus the constant \(49\) in equation (3) is exactly \(46+3\).
The physical thermal partition, normalized by the physical top to
the power \(N\), is at least one. Jensen's inequality consequently
bounds its mean excitation energy by the first-power log trace
ratio divided by \(N-1\), as stated.

The kinetic and potential operator inequalities are applied in their
own presentations. In each, the same
\(\lambda_0^{3N^3}\) cancels against the physical top lower bound.
The remaining constant is
\(18+3/2=39/2\), with the displayed determinant and Haar-ball terms.
Spatial translation and cubic symmetry permit division by exactly
\(3N^3\). No plaquette multiplier is moved between the two frames.

I checked the threshold calculation: the derivative of the kinetic
right side in equation (4) is \(111/(70\beta)\); its value exceeds
\(13/2>111/70\). Its ratio to \(\beta\) is therefore decreasing.
The four strict logarithm bounds at \(\beta=128\) put it below
\(82/3<128/4\). Both required conclusions follow for every
\(\beta\ge128\).

## 2. Complete weighted polar estimate and the correct thermal state

Both equalities \(X_h-X=XR=X_hR_h\) follow from the exact bounded
multiplication factors and commutation of the ordinary constant Haar
translation with the entire \(K\). The one-bond factor derivative
has norm at most twelve. Four incident spatial plaquettes contribute
at most \(\beta\) to the half logarithmic scalar derivative.
Integrating the complete matrix differential equation gives
\(\|R\|,\|R_h\|\le e^{(\beta+12)|h|}-1\), including the inverse
relative increment.

I independently expanded equation (6):

\[
S_hR_h=S_h-U_h^\dagger US,\qquad
R^\dagger S=S_hU_h^\dagger U-S.
\]

Their difference is exactly its left side. In complete left and
right eigenbases, each entry is a convex combination, with opposite
signs, of the two relative entries. Squared convexity followed by
the full column sum proves equation (7). The state must commute
with the right positive factor \(S\); no operator-norm bound for
arbitrary polar perturbations is assumed.

The physical thermal columns are a valid commuting density for
\(S\). Their shifted daughters are evaluated in the full kinematic
space. The polar unitary is gauge equivariant and carries the entire
thermal state to the kinetic presentation. Finally,

\[
V_hU-UV_h=V_h(U-U_{-h})
\]

places the polar estimate at the negative shift with the original
unshifted thermal density. It does not apply the lemma to a
noncommuting translated density. This verifies the triangle bound
in equation (8).

## 3. Fixed shift and complete four-leaf uncertainty

For \(0<h\le1/\beta\), the full-spectrum logarithmic bound gives
the translation price \(3h\): below spin \(\beta\) its ratio is at
most \(3\beta h^2/2\le3h/2\), and above it the two branches
\(3h^2j/2\) and \(6/j\) meet at \(j=2/h\), with value \(3h\).
No representation is removed.

At the exact choice \(h=1/(32\beta)\), the sum of all three kinetic
translation squares is at most \(9/128\). Also
\((\beta+12)h\le35/1024\). The complete potential translation norm
therefore obeys the displayed rational bound

\[
\frac3{2\sqrt{32}}+\sqrt6(e^{35/1024}-1)
\le\frac{15}{56}+\frac{175}{1978}<\frac38.
\]

Transporting the entire clover by \(U_j(x)^{-1}\) preserves its full
color square. That transport is independent of the varied remote
link. Its positive leaf alone acquires right multiplication by
\(e^{-hT_k}\); all four original leaves and their interference remain.
The identity \(T_k^2=-I/4\) gives exactly equation (11), including
the positive sine term. The complete clover coefficient is minus
one half of the four leaf traces, so its change has supremum
\(\sin(h/4)\).

Gauge invariance annihilates each uncontracted transported leaf trace.
The expected scalar plaquette is at least \(3/4\). Consequently
the main summed commutator magnitude is at least \(3h/8\), and
replacing its final translation by the identity costs at most
\(3h/16\). The surviving magnitude is at least \(3h/16\).
For the upper estimate the inverse-translation and translation
differences have equal norms on each original thermal column.
Summing all three colors before Cauchy's inequality yields

\[
\frac{3h}{16}
\le\frac34
   \left[\sum_k\langle(F_{ij}^k)^2\rangle\right]^{1/2},
\qquad
\sum_k\langle(F_{ij}^k)^2\rangle
\ge\frac{h^2}{16}
=\frac1{16384\beta^2}.
\]

## 4. Original complete magnetic contact and replay

The inherited four-output canonical anticommutation identity is used
in the same potential frame and the same thermal state.
The full \(B_m^{-1}\) is at least \(2I/13\), giving the coefficient
\(4/13\) without discarding any off-diagonal site or color entry.
There are exactly \(3N^3\) clovers. Hence

\[
\frac4{13}\,\frac3{16384\beta^2}
=\frac3{53248\beta^2}.
\]

This is the contact of the original padded complete magnetic mark.
It is not obtained by multiplying individually mapped coincident
Grassmann fields. All four output spinors, the original signed
normalization and both source orders are retained.

I independently ran the frozen checker. All 1,229 exact assertions
passed, including the 64 complete occupation blocks, 128-dimensional
polar fixture, weighted Sylvester and negative-shift identities,
noncommuting-placement counterchecks, all four clover leaves,
all four spinor by three color source positions, and every threshold
constant. These are exact algebra fixtures, not a gauge quadrature.

**Verdict:** accept both bounds in equation (1) for \(m=-1/2\),
\(\beta\ge128\), \(3\mid N\), \(N\ge36\). On the prescribed
\(\beta=4\log N\) family the stated condition is \(\log N\ge32\).
The proof establishes an actual thermal contact lower bound.
An arbitrary propagated-current density need not commute with \(S\);
the separated-current comparison and original Ward sign remain
unproved. No new milestone credit is certified.

**Signed:** ChatGPT GPT-6 Astra Pro, /root/vacuum_margin.
