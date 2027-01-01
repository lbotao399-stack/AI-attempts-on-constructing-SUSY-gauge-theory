# Exponential locality of the integrated gauge correction

[Trace reduction](LINEARTRACE.md) · [Free inverse](FREEINVERSE.md) · [Cutoff](CUTOFFSHIFT.md) · [Verification](VERIFY.md)

Take the first gauge response \(G_N^c\) identified by
[the integrated coefficient theorem](EXCHANGE.md). For a unit
coarse coordinate \(e_a\), let \(s(a)\) be the actual fixed
crossing edge, with its color, and write
\(d(a,b)\) for the periodic sup distance between the fine tails
of \(s(a)\) and \(s(b)\). Distinct colors or orientations may
have zero distance. The theorem works on this pseudometric.

[`LocalResponse.exponential`](ChargeLimit/ReachDecay.lean)
gives **one** \(0<p<1\) and \(M>0\) such that, simultaneously
for every period \(N\ge1\), every admissible collar
\(c(g)=k(\operatorname{Re}\operatorname{tr}g)\) and every pair of
coarse coordinates,
\[
  |G_N^c(e_a,e_b)|\le
   \tfrac M2(1+|\eta_c|)p^{d(a,b)},\qquad
  \eta_c=k'(2)/k(2).
\]
Thus a bound on the single intrinsic derivative controls the
whole family. [`weighted`](ChargeLimit/ReachWeighted.lean) also
gives a volume-independent bound for every absolute polynomial
row moment on any embedded subfamily of links. No translation
invariance or infinite-volume representative enters the proof.

## The two parts of the estimate

1. [`exists_core`](ChargeLimit/ReachCore.lean) gives one exponential
   \(Kq^d\) bounding the entries of the inverse free Hessian \(R\)
   and the fine coordinates of \(Z_a\), the optimizing linear lift
   of \(e_a\). The input to the projected stationary equation
   [is a single crossing coordinate](ChargeLimit/ReachSeed.lean).
   The result uses the exterior estimates for the inverse and
   the derivative of the stationary solution.
2. For the classical quadratic form \(H_0=D^2\mathrm{Chart.action}_{c,0}(0)\),
   [orthogonality](ChargeLimit/ReachSchur.lean) gives
   \(H_0[Z_a,Z_b]=H_0[Z_a,e_{s(b)}]\).
   Only six faces contribute. The resulting exponential estimate
   is independent of \(c\), since the zero-parameter action itself
   is independent of \(c\).
3. For the translated free Hessian \(B\), put
   \(J(X)=DB(0)[X]R\), \(T(X,Y)=D^2B(0)[X,Y]R\) and
   \[
      P(X,Y)=\operatorname{tr}T(X,Y)-\operatorname{tr}(J(X)J(Y)).
   \]
   [ReachSparse](ChargeLimit/ReachSparse.lean) expands each product
   entry using at most six faces and twelve free inputs per face.
   With \(u,v\) free coordinates the resulting estimates have the form
   \[
     |J(Z_a)_{uv}|\le C q^{d(s(a),u)+d(u,v)},\qquad
     |T(Z_a,Z_b)_{uu}|\le C' q^{d(s(a),u)+d(s(b),u)} .
   \]
   Here \(d\) on fine coordinates has the same periodic convention.
   [ReachWalk](ChargeLimit/ReachWalk.lean) extracts a factor
   \(p^{d(a,b)}\), \(p=\sqrt q\), along either path. The remaining
   one or two geometric sums are uniformly bounded since the
   radius-\(n\) cube has at most \(12(2n+1)^4\) coordinates.
   See [ReachTrace](ChargeLimit/ReachTrace.lean) and
   [ReachPair](ChargeLimit/ReachPair.lean).
4. Polarization of the original diagonal response yields the
   [exact identity](ChargeLimit/ReachIdentity.lean)
   \[
     4G_N^c(e_a,e_b)=P(Z_a,Z_b)+P(Z_b,Z_a)
                         +2\eta_c H_0[Z_a,Z_b].
   \]
   Both orderings are retained. The trace cycling, polarization and
   the factor of four are checked in Lean.

This controls the first correction extracted from the Haar integral.
It gives no exponential decay claim for the massless fermionic
Hessian or the interacting finite-coupling measure.
