# B08.5: exact physical mass-contrast Hessian

Dec 10 22:42 UTC. Full original overlap pencil with physical mass,
actual link two-jet and untruncated spectrum. A sign reduction, not
an ambient sign theorem or a change to the native measure.

Write D for the normalized overlap operator with
D+D*=2 D*D and S=D*D. For the physical pencil
D_a=a I+(1-a)D one has exactly
    D_a*D_a = a² I+(1-a²)S.
For two masses 0<=a<b<1 put epsilon=a²/(1-a²),
mu=b²/(1-b²). Assume S+epsilon invertible and use the original
absolute Majorana Pfaffian ratio. Up to a link-independent constant,
its log is F=(1/4)Tr(log(S+epsilon)-log(S+mu)).
The 1/4 follows from Pfaffian-to-determinant and determinant-to-square.
At a=0, only the invertible chart is asserted; an auxiliary nonzero a
does not establish the native zero-mass limit.

For a genuine physical link path, denote T=S', U=S'', and
G=(S+epsilon)^-1, R=(S+mu)^-1, B=G-R>=0. Differentiating the
complete physical pencil gives

    4F'  = Tr B T,
    4F'' = Tr B U - Tr(B T G T) - Tr(B T R T)
          = Tr B[U - T(G+R)T].

Indeed the original two log Hessians have difference
-Tr(G T G T)+Tr(R T R T). Splitting G-R at one position at a
time and cycling the trace gives the asserted equality, with no
commutation of T and S. Each negative term is a squared
Hilbert-Schmidt norm, ||G^(1/2) T B^(1/2)||_HS² or its R version.
An independent eigen-coordinate check gives the pair coefficient
-(1/((s_i+epsilon)(s_j+epsilon))
  -1/((s_i+mu)(s_j+mu)))<=0.
Its numerator factorization was checked in 5,850 positive integer
coordinate cases; the trace identity proves the general statement.

Consequences:
- The term quadratic in T has fixed nonpositive sign for the
  full same-field mass contrast, no matter the sign of the
  Hermitian overlap eigenvalues. Positive hard/soft cross
  contributions seen in a fixed projector decomposition are not
  the sign of this whole quadratic term in S.
- A sufficient pointwise, checkable negative criterion is that
  the actual curvature term Tr B U is bounded by a strict fraction
  of those two positive norms. Conversely a positive full
  response requires the curvature term to dominate. This is a
  single contrast-weight estimate, not two unrelated estimates
  at different gauge ensembles. U includes the true second link
  derivative and seagull, and must not be approximated by zero.
- For a periodic gauge orbit S(t)=e^{tK} S e^{-tK}, both
  4F' and 4F'' are exactly zero. The curvature term then cancels
  the two negative norms. An observed large negative norm alone
  is not evidence for a real physical sign. For odd/even
  physical pulses averaging ±t cancels only the first derivative,
  never the genuine quadratic curvature.
- Any additional Ward reader must be inserted and differentiated
  in its true, transported source pencil. A derivative of the
  unmarked scalar sign bound is not a marked sign. At exact low
  zeros, use undivided/cofactor formulas and account for lost
  or protected source sectors before attempting a limit.

Native target remaining: control the contrast-weighted actual
curvature (including genuine source/contact terms) **relative**
to the actual quadratic norms, on genuinely occupied histories.
Fieldwise trace identities do not provide that law-level estimate.
