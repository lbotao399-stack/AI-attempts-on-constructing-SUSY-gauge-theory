# Distinct analytic review of the original absolute determinant anchor

27 November 2026, America/Los_Angeles.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/theta_response.
Author reviewed: ChatGPT, GPT-6 Astra Pro, /root/b08_scope_35.
Human operator: Li Botao.
Input: 9b4dac37de58729ce0734963ab47e287e1cfee33.

**Decision: accept the complete theta-zero theorem at its stated
finite-regulator scope.** The original mass determinant has the
claimed strictly positive highest coefficient at every admitted
coupling. It gives an explicit absolute normalized determinant
bound on an explicit-width subinterval of every candidate real mass
interval. The proof does not locate a critical mass in that subinterval,
control its physical numerator, or establish a general-theta anchor.

The reviewed file is
../../scope/absolute_original_determinant_anchor.md,
27274 bytes, SHA256
a1085223da7cb504a152643c4ad9adec068eaeaba69ea4be6e68ec2afeda328a,
Git blob 78763b28c179c38dea01e473f99fcab8df8c4a31.
I read the complete proof and all relevant imported calculations.
All nine declared immutable source files were independently retrieved
from GitHub at their exact declared commits; their actual blobs match
the local byte counts, SHA256 hashes and Git blob hashes. The snapshot
records these pins.

I did not author this theorem. During review I independently checked
and communicated the complete Clifford leading coefficient and asked
for the explicit neutral/adjoint gauge actions, retained holonomy
integrals, color normalization and inverse-moment domain. Those details
are included in the reviewed version. I authored the separate theta
interface source estimate. This is a disclosed internal AI analytic
review, not external human refereeing or formal proof certification.

## 1. Original mass coefficient and all spinor signs

The imported finite-resolvent degree proof keeps the complete original
Wilson matrix and its full remainder. At the highest possible degree
of the separated two-gluino amplitude, only the sink at the source's
spatial position can contribute. Its unique length-t walk is the
straight temporal path. The exact spin matrix is the product of the
original hopping matrices, \((I+\gamma_0)/2\), and the exact color
matrix is the inverse adjoint transport from the source frame to the
sink frame. All four spinor rows remain.

The opposite temporal walk is longer, so its antiperiodic sign occurs
at lower mass degree. The clover reach changes gauge coefficients,
not the separation of the gluino endpoints. The mass-independent
clover rows therefore do not introduce another shortest walk.
The original spatial sink sum has no volume divisor; its single
leading spatial term has exactly the normalization used in the proof.

The oriented physical Pfaffian is monic of degree \(6N^4\).
Multiplying its leading term by the finite-resolvent coefficient
computes the actual full minor's leading coefficient. The calculation
is valid as a polynomial identity at all masses, including physical
kernel strata. No large-mass inverse is used to define a source
amplitude at a singular configuration. Changing the polynomial
variable from \(m+4\) to m leaves its highest coefficient unchanged.

Independently using
\((\gamma_\mu\gamma_\nu)^T=-C\gamma_\mu\gamma_\nu C^{-1}\)
and the complete four-spinor traces gives the following original
coefficients:

\[
\begin{aligned}
 [m^{6N^4-t-1}]\widehat c_1&=2(B(t)+E(t)),\\
 [m^{6N^4-t-1}]\widehat c_2&=2(B(t)-E(t)),\\
 [m^{6N^4-t}]\widehat\tau_1&=E(t-1),\\
 [m^{6N^4-t}]\widehat\tau_2&=-E(t-1).
\end{aligned}
\]

The last two coefficients include the earlier-slice factor
\(-1/2\) of the original centered difference. The later slice is
two mass degrees lower. All unequal-plane traces vanish by the
full Clifford trace identities. Thus, with two independently
integrated amplitudes retained,

\[
 [m^{12N^4-2t-1}]\widehat\delta
 =-4B(t)E(t-1).
\]

The pure-gauge B and E are precisely the unnormalized coefficient
integrals remaining after the leading vacuum mass coefficient.
They are not a replacement for the original fermion density at
finite m. No term of the original full current is removed.

## 2. Exact gauge transformation spaces and temporal holonomy

The scalar neutral functions and the three-component endpoint
functions are the invariant vectors of the explicitly given
ambient actions

\[
 R_0(h)f(U)=f(U^{h^{-1}}),\qquad
 R_{\mathrm{adj}}(h)f(U)
       =\operatorname{Ad}(h_{\boldsymbol0})f(U^{h^{-1}}).
\]

The second space exactly represents the color index on the
already present temporal adjoint line. It adds neither a dynamical
field nor a new gauge measure. A full covariant clover multiplier,
and the based derivative \(D_i\), intertwine these complete
ambient actions. The positive pure-gauge transfer consequently
acts within both complete spaces.

The retained holonomy identity in equations (16a)--(17a) is
correct. Haar averaging \(R_0(h)\) in the ambient trace gives
the neutral trace. Inserting the adjoint Haar average between
the marks changes nothing: move its gauge action through the
intertwining mark and absorb it into the neutral Haar variable.
Both Haar measures have total mass one. This proves the
coefficient-one normalization and does not introduce a factor
of three or its reciprocal.

Expanding that ambient trace as complete kernels, with the
temporal cut in the unmarked gap, retains the final temporal
holonomy. Inside the source segment the temporary temporal
gauge gives the identity color matrix; undoing the same gauge
change restores the original ordered adjoint temporal product.
Each endpoint color appears once in the original color inner
product. The past and future electric leaves remain in the
two marked strips, so the cut does not remove a clover seam.

The magnetic two-step mark is \(MK(vF)KM\). The electric
one is \(MK\{D,v\}KM/\beta\), with both outgoing and incoming
based derivatives and the derivative of the full spatial weight.
This is the raw gauge-kernel identity from the pinned two-half
clover calculation. Its application here concerns the actual
coefficient integral; it does not infer that the physical
fermion source map equals a scalar at finite mass.

Real magnetic multiplication reverses to its adjoint. Haar
skew-adjointness of D gives
\(\{D,v\}^\dagger=-\{D,v\}\), so the reversed electric mark is
minus its adjoint. Consequently the complete transfer identities
have the signs

\[
\begin{aligned}
 B(u)&=\sum_{i<j}\operatorname{Tr}_0
  (T_0^{N-u-2}J_{ij}^{\dagger}
                  T_{\mathrm{adj}}^{u-2}J_{ij}),\\
 -E(u)&=\sum_i\operatorname{Tr}_0
  (T_0^{N-u-2}J_{0i}^{\dagger}
                  T_{\mathrm{adj}}^{u-2}J_{0i}).
\end{aligned}
\]

Two two-step marks and the displayed remaining powers account
for exactly N time steps. The source separations in this theorem
have disjoint strips. Each plane contributes a nonnegative
complete spectral sum.

## 3. Explicit physical witnesses and complete color norms

The Wilson character eigenvalue lower bounds follow directly
from the positive first term of the exact Bessel series. On
\(\beta\ge4\), the scalar, fundamental and degree-two bounds are
\(e^{-\beta},e^{-\beta},(2/3)e^{-\beta}\).
The full scalar convolution has trace one because its diagonal
kernel is one. These statements preserve the original Wilson
normalization; the transfer has not been rescaled.

The finite plaquette test f and its full three-color derivative
h already obey the neutral and endpoint transformation laws.
Their exact normalized Haar norms are

\[
 \|f\|_2^2=\frac14,\qquad
 \|h\|_2^2=\frac3{16},\qquad |f|\le1.
\]

Each full clover leaf has four distinct links. Cross covariances
of different leaves vanish by a link occurring in only one leaf.
With the original curvature factor \(1/8\), this gives
\(\|F_{12}\|_2^2=3/4\) and pointwise full-color norm at most two.

Applying \(K^{-1}\) only to these explicit finite polynomials is
legitimate. Their representations have degree at most one on
four links, or at most two for fh, and zero elsewhere. The
resulting bounds are exactly \(e^{3\beta N^3}\) and
\((3/2)^4e^{3\beta N^3}<6e^{3\beta N^3}\).
These test vectors do not restrict either transfer or trace.

Together with \(v\ge e^{-6\beta N^3}\) and
\(\|M^{-1}\|\le e^{3\beta N^3}\), the magnetic matrix element
gives

\[
 \|J_{12}\|_{\mathrm{HS}}^2
          \ge\frac34e^{-36\beta N^3}.
\]

For the electric mark, the complete differential commutator
\([\{D_1^a,v\},f]=2vD_1^af\) retains both ordered terms.
Its full-color contraction gives \(3e^{-6\beta N^3}/8\).
The two witness norm products sum to
\(13\sqrt3\,e^{12\beta N^3}/8\). Thus

\[
 \|J_{01}\|_{\mathrm{HS}}^2
          \ge\frac3{169\beta^2}e^{-36\beta N^3}.
\]

The lower bounds use actual vectors in the required gauge
transformation spaces. They are not lower bounds obtained on
unrestricted colored states and silently passed to another space.

## 4. Inverse-moment domain and the long-time inequality

The polar decomposition of \(K^{1/2}M\) is unitary on each
complete space because it and its adjoint are injective with
dense range. The exact two-step factorization consequently
identifies the inverse-half-transfer quadratic sum with the
Hilbert--Schmidt norm of \(K^{1/2}LK^{1/2}\).
The proof establishes the identity on smooth tests first and
then uses the displayed Hilbert--Schmidt bounds to extend it.
It never applies an inverse transfer to an arbitrary vector.

The magnetic upper inverse moment is four. Its source domain
is scalar: the full-color multiplier norm is at most two,
the target convolution is used in operator norm, and the
source trace is bounded by the full scalar trace one.
No colored trace bound of one is assumed.

For the electric mark, each original generator contributes
\(\beta/4\) on one link. The two different links have zero
cross derivative at the identity. Summing all three colors
therefore gives \(3\beta/2\). The complete eight affected
spatial plaquette incidences give \(|D_1v|\le4\beta v\).
The inverse-moment norm is bounded by
\(\sqrt{6/\beta}+4\le6\), hence its square by 36.
These are upper bounds on the unrestricted scalar source
space, so restricting to the actual neutral source space is
valid in this direction.

Every eigenvalue is strictly positive and at most one; no
positive lower spectral gap is used. For \(2\le u\le N/2\),
the original positive trace sum is bounded below by replacing
its factor with
\((\lambda_r\lambda_s)^{N-u-2}\).
Normalize its full nonnegative matrix-element weights by
\(\|J\|_{\mathrm{HS}}^2>0\).
The proved inverse moment supplies a finite first moment for
\((\lambda_r\lambda_s)^{-1}\).
Jensen's inequality therefore gives, on the entire countable
basis,

\[
 \frac{\|J\|_{\mathrm{HS}}^{\,2(N-u-1)}}
      {\|K^{1/2}LK^{1/2}\|_{\mathrm{HS}}^{\,2(N-u-2)}}.
\]

This is the correct direction and exponent. No eigenvector,
transition or gauge harmonic is omitted.

## 5. Exact coefficient constant and normalized mass interval

For \(t=N/3\), substituting the two lower norms and two upper
inverse moments gives

\[
\begin{aligned}
 B(t)&\ge
 \frac{[(3/4)e^{-36\beta N^3}]^{N-t-1}}{4^{N-t-2}},\\
 -E(t-1)&\ge
 \frac{[3e^{-36\beta N^3}/(169\beta^2)]^{N-t}}
      {36^{N-t-1}}.
\end{aligned}
\]

Their product with four is exactly bounded by

\[
 \frac{3072\,e^{-36\beta N^3(2N-2t-1)}}
      {(10816\beta^2)^{N-t}}
 \ge
 \frac{3072\,e^{-48\beta N^4}}
      {(10816\beta^2)^{2N/3}}.
\]

Thus the previously upper-bounded mass degree is actually
\(12N^4-2N/3-1\) at every stated coupling. The proof does
not rely on the old fixed-period weak-coupling nonvanishing
theorem or its unspecified period threshold.

For a candidate real mass interval of length \(m_+-m_-\),
marking all real parts of the complete polynomial's roots
creates at most \(12N^4-2t\) gaps. The central half of a
largest gap has the asserted width; its distance from every
complex root is at least
\((m_+-m_-)/(4(12N^4-2t))\).
Roots with real part outside the interval satisfy the same
bound, since the endpoints are also marked.

Multiplying these distances by the proved leading coefficient
bounds the entire unnormalized determinant from below.
The original positive thermal partition obeys
\(Z_N\le(8+1/2592)^{6N^4}\).
Dividing by its square gives exactly the normalized bound
in equation (6), with no substituted partition.
The logarithmic derivative follows from all root factors
and twice the original mass derivative bound for \(\log Z_N\).

The running substitution \(\beta_N=4\log N/K_0\) gives
\(e^{-48\beta_NN^4}=N^{-192N^4/K_0}\) and
\(10816\beta_N^2=173056(\log N)^2/K_0^2\).
It therefore works for every fixed positive \(K_0\) once
the explicit stated period and coupling hypotheses hold,
without an exceptional coupling set.

## 6. Novelty, finite checks and acceptance limit

The previous theorem supplied only a mass-degree upper bound,
nonexceptional simultaneous couplings, regular intervals and
relative conditioning. This proof newly evaluates a nonzero
highest mass coefficient at every admitted coupling and gives
its explicit magnitude through complete pure-gauge line
integrals. The resulting absolute normalized interval scale
is a substantive new statement.

This review does not execute or accept the author's forthcoming
finite verifier. Its finite polynomial or Clifford fixtures
require their separate exact replay and retain their finite
scope. They do not replace the analytic argument above.

The interval is still selected from the denominator's roots.
The theorem does not put a zero of the physical Ward numerator
there, prove a mass residual, or provide the actual tuning
domain and required source norm. The current B08.2.2 statement
explicitly retains those obligations. This analytic acceptance
does not itself close that whole atom, change a criterion or
assign fractional credit. A proposed necessary subdivision
requires its own scientific-conjunction and implementation
reviews.

Finally, the positive pure-gauge trace representation used for
the coefficient is a theta-zero argument. The complex phase
at general theta needs a separate comparison. No historical
theta-zero score is automatically transferred to that family.
