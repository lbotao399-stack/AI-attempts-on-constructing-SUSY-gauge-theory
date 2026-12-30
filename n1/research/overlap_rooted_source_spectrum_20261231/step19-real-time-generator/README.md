# Step19: exact strong infinitesimal generator of actual real-time unitary group

Native Dot, no Codex/remote writes; exact same canonical Hilbert and
Euclidean energy H already proved in step19-generator. Builds on
step19-spectral-flow (R=(I+H)^−1 and exact heat identity) and
step19-real-time (actual strongly continuous unitary group on the
same Hilbert). Prior manifests checked and unchanged. Original #2107
physical source/normalization/positivity/common translation/diagonal
boundedness assumptions remain; see earlier README source pins.

1. PhaseFTC: exact scalar weighted FTC, for real-spectrum z including 0:
      z(F_t(z)−z) = i(1−z) integral_0^t F_s(z) ds,
   F_t(z)=z exp(i t (Re z^−1−1)). Defined for all real t using
   oriented interval integrals; z=0 is exactly zero. Bundled
   continuous-map of compact complex spectrum of R, commute its
   evaluation and CFC algebra hom with Bochner interval integral:
      R(X_t−R) = i(1−R) integral_0^t X_s ds.
   Here X_t=F_t(R) is actual weighted CFC map already constructed;
   no discontinuous bare phase or Borel operational calculus used.
   Use actual U_t R=X_t, R U_t=U_t R, R X_t=X_t R. Cancelling
   injective R gives for ANY y in the Hilbert
      U_t(Ry)−Ry = i integral_0^t U_s(y−Ry) ds.
   Strong continuity of U_s supplies integrability on all intervals
   and norm-topology FTC at t=0. Thus derivative exists for all Ry
   and equals i(y−Ry), no approximation of domain by eigenvectors.

2. RealTimeDomain: using the exact H+I inverse graph, for every
   x in the Mathlib LinearPMap generator's actual domain, the
   two-sided strong derivative of U_t x at t=0 equals +iHx.
   Conversely any strong derivative v on any vector x implies
   Rv=i(x−Rx), by differentiating the already-proved commutation
   relation. Therefore x=R(x−iv) and x belongs to the *actual*
   prior H domain with v=iHx. This is domain equality, not just
   existence, essential selfadjointness, or unspecified core.
   The same unitary group carries dom H to itself with
   H U_t x=U_t H x. In particular every E-fixed vector (including
   the previous normalized actual OS vacuum) is U-fixed for all
   real t, by Rv=v and the exact vector integral equation.

All results are mathematical on the actual pinned OS Hilbert,
conditional on the unchanged physical source and operator inputs.
No Minkowski local fields, Wightman OS analytic continuation,
joint translation spectral measure, forward cone, superalgebra,
boosts, or full Step19/overall proof claim. No new library
build beyond the exact spectral-flow overlay; Lean 4.32.0,
Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
