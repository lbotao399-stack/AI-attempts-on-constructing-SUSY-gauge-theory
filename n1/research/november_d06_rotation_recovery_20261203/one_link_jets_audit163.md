# R163 independent review: smooth cutoff and fixed-roster local trace jets

Reviewer: native ChatGPT Astra, fiber_review163, for human operator
Renko6626. December 12, 2026 UTC. Original Wilson–Majorana D06 Issue
#300 / evidence PR #303, input
`3fc82f91f059173cc1fcc51cd60450feedb2cc88`. Internal AI mathematical
review only. Reviewed the exact staged
[one_link_jets163.md](one_link_jets163.md) Git blob
`86f7f5d3c1036e9e56d053885d81de354624d46e`; it differs from the
author's delivered note only by a trailing newline.

**Verdict: accept the fixed-roster trace-jet bound and the stated
integrated equivalence of the positive representatives.** This audit
does not review the separate quartic discriminator.

- **Fourier degree survives smoothing.** I checked the exact pins
  R134 `collective134.md` `97ad7d945335f44be0571344c4142ff9559f9e96`,
  R134 `clip_entropy134.md` `910b34a068585baa255d1135b4571d86ac7204f4`,
  R154 `mask_gap154.md` `199289fca28db4431575d9f1cfdf02c29449ab5c`,
  and R162 `shared_tree_masks162.md` `f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0`.
  Fixed-order angle derivatives are bounded by \(C_j u^{-j}\)
  directly on the rescaled smooth initial ramp; probability
  convolutions do not increase those sup norms. Separately, each of
  \(j\le n\) different uniform factors can be differentiated as an
  endpoint difference of norm \(n/\delta\), establishing the
  preserved high-order bound independently of derivatives of the
  bump. The whole convolution has radius \(\delta\) and retains
  exact plateau margins, so the same tan derivative and angle
  periodic integration by parts estimates apply. At order \(j\)
  on the spectral interval, polynomial Markov costs \(k^{2j}\);
  summing the tail beyond \(r'\ge L n/u\) costs at most a fixed
  polynomial in \(r'\) times \((C/L)^n\). Since \(\beta=4\log N\),
  this beats every fixed power of \(N^{-1}\) for each fixed \(j\).
  This last quantifier is not a bound uniform in a growing
  derivative order. The read degree remains \(O(\beta^2\log\beta)\).

- **Normalization and old global hypotheses.** The edited ramp is
  nonnegative and bounded by one, and leaves the good gap in the
  exact-log plateau. It retains \(L(s)\le\log\max(s^2,u^2)\);
  the R134 same native bad-comass bound controls the complement
  after the same positive original signed normalization. Multiplying
  the scalar error by the trace dimension and taking the exponential
  still gives a superpolynomial small relative good-band error;
  both local mass marks agree with the same actual inverse mark on
  that band. Thus the comparison is integrated for bounded or
  fixed-polynomial-price tests at homogeneous mass, not a pointwise
  comparison of old and new held-fiber laws. The inherited global
  R134 Hessian proof (5) separately only needs the retained bounds
  on \(f,f'\), the shifted sandwich, the supported first and second
  stencils, and the original local heat diagonals. Consequently the
  R154 Bochner strong-mask gap is inherited at fixed strong
  exteriors; it is not inferred from summing the new single-link
  jets. The bad-staple estimate uses the fixed six-face native
  cluster event (then its union over links), not an extensive
  comass estimate on a conditional law.

- **Divided differences.** The exact high-band correction is
  \(u^2/[s(s+iu)(s-iu)]\); repeated derivatives on one of its
  three factors give the advertised fixed-order
  \(u^2/(|s|+u)^{j+3}\). On the transition intervals,
  \(\arccos(s/B)\) has uniformly bounded fixed-order derivatives
  and only the step's \(u\)-scale is paid. In the recurrence, if
  \(M>2m\), the two extreme-modulus real nodes are separated by
  more than \(M/2\), by the reverse triangle inequality. If
  \(M\le2m\) but signs differ and \(M>2u\), the largest modulus
  plus any opposite-sign modulus is at least \(M/2\). The two
  shorter terms pay inverse separation \(2/M\) by the weight
  \(w\ge1/M\) of the omitted node in each. Otherwise the convex
  hull either lies at comparable distance from zero on one side
  or lies entirely in \([-u,u]\). The ordinary repeated-node
  Hermite integral uses the derivative cap there; its target
  product has the right degree \(u^2 M^{-j-3}\). The truncation
  error uses the same integral at fixed \(j\). No division by a
  zero eigenspace or spectral gap off the native good event
  is needed.

- **Signed rational cycle versus positive absolute sums.** The
  first trace derivative is \(\tfrac12\operatorname{Tr} f_R(H)H'\).
  Differentiating \(f_R\) as a matrix polynomial and using the
  spectral Fréchet identity creates \(m\)-leg cycles with
  divided difference of order \(m-1\), including repeated nodes
  by polynomial continuity. Higher path derivatives of \(H\)
  use shorter cycles and are supported inside the same fixed
  endpoint/site roster. For \(g\), bounding entries of each
  local \(EJE^*\) by \(C\|E^*\psi_i\|\|E^*\psi_j\|\) leaves
  products of positive endpoint traces of \(z(H)\) and
  \(w(H)\), the native \(O(1)\) and \(O(1+\log\beta)\) quantities.
  The free rank, not the full trace size, pays for the
  approximation remainder. For \(r\), take the real part after
  cyclic summation of the resolvent product in real derivative
  directions: conjugation is matched by reversing the cyclic
  order (or summing the permutations of the self-adjoint
  derivatives). Equivalently average the two complex shifts
  from \(r(s)=\tfrac12[(s+iu)^{-1}+(s-iu)^{-1}]\), which is
  valid for each cycle separately regardless of complex entries.
  The exact product bound uses the finite-dimensional compressed
  matrices \(E^*(H\pm iu)^{-1}E\), the pinned shifted form sandwich
  and local \(A^{-1/2}E\) bound, not absolute values of their
  spectral entries. Hence each order \(k\) costs at most
  \(C_k(1+\log\beta)^{k-1}\) when both the roster and order are
  fixed. In particular the whole-action one-link cubic bound
  is \(O(\log^2\beta)\), but the proof gives no simultaneous
  extensive higher-order Hessian bound or spectral locality
  for the full retained source.

Analytic review only here; the finite checks in any companion packet
do not formalize the Fourier, matrix norm, or normalized measure
arguments. No change to D06 acceptance, the obstruction register,
or route scores.
