# Actual original autocorrelation collar: derivative-square majorant without inverse at zeros

This is a new original local force/owner source, distinct from the finite full-force transfer identity. Use the literal original #2148 pinned ActualFiniteSU2OverlapU01.lean blob9287938d111acdb9cd5f71a1e66870e27af6f243: b(v)=cutoffBump(fundamental v), c(u)=∫ b(v)b(u^-1 v)dHaar(v), wβ(u)=exp[(β/2)traceReal u] c(u). Here on the actual compact SU(2) group
 s(v)=1-240²(2-ReTr v), b(v)=exp(-1/s(v)) if s(v)>0, and b=0 otherwise.
This is the actual smooth collar/autocorrelation, not a Wilson-only replacement.

Fix a finite ordered list of raw left/right Lie derivative directions at bounded normalized matrix norm. On the compact group the true smooth trace scalar s and all its fixed-order derivatives are uniformly bounded. For any fixed order r, the derivative of b in the positive chart s>0 is b times a polynomial in s^-1 and derivatives of s; induction by ordinary product/chain rule gives this formula even for ordered mixed left/right directions. At s=0 every fixed derivative extends by zero because exp(-1/s) dominates every inverse power. Hence b is C∞ globally, and all expressions |D^r b|²/b, defined to be zero where b=0, are bounded. More sharply, for each fixed 0<α<1,
  |D^r b|²/b <= C_{r,α} b^α
pointwise, with the SAME support. This follows on s>0 by bounding s^-M exp[-(1-α)/s], on 0<s<=1; at zero both sides vanish. No logarithmic derivative of b at a zero is asserted.

Differentiate the actual c(u) under the compact Haar integral. It is convenient to use c(u)=∫ b(uw)b(w) dw (left Haar change of variables only); or keep the original formula. For fixed order r the derivative of b(u^-1 v) along any literal u-turns has the same form and bound, uniformly in v, since derivatives of s(u^-1v) along these smooth bounded group directions are uniformly bounded on the compact product. Thus
  D^r c(u)=∫ b(v) D^r_u[b(u^-1v)] dv.
Use weighted Cauchy-Schwarz, with ZERO convention at the vanishing second bump:
  |D^r c(u)|² <= c(u) * ∫ b(v) |D^r_u b(u^-1v)|²/b(u^-1v) dv.
At every point with zero bump all derivatives are zero; therefore this inequality involves no division by a zero integrand. Define the softened actual autocorrelation
  c_α(u)=∫ b(v)^α b(u^-1v)^α dv.
Since 0<=b<=1, the second factor is <=C_{r,α} c_α(u). Consequently the genuine uniform inequality is
  |D^r c(u)|² <= C_{r,α} c(u) c_α(u).
The softened c_α is nonnegative positive type by the very same original Haar autocorrelation proof. It has EXACTLY the same zero set as c: the two products under the integrals vanish at identical points, and any positive-measure overlap is preserved under α-power. Thus its support has the same true fundamental/adjoint cap and H gap. This is a local positive-type derivative-square replacement with unchanged actual support geometry; it does not authorize replacing the full fitted gauge law by c_α on every plaquette.

For the actual Wilson-collar factor wβ=exp(βt/2)c, t=ReTr u, ordinary first derivative product rule gives
  |D wβ|² <= 2 exp(βt) [(β/2)^2 |Dt|² c² + |Dc|²].
Therefore, without dividing where wβ=0, the exact useful bound is
  |D wβ|² <= C wβ exp(βt/2) [β² |Dt|² c + c_α].
For a literal stored-link derivative on a true elementary plaquette, |Dt|<=C ||u-I|| by traceless-generator insertion and unitary cyclic transport (the prior actual force note), hence β² |Dt|² is the real physical weak/strong price, not a spurious volume factor. Higher fixed derivatives give analogous finite sums of actual Wilson derivative factors and c_α; no uniform-in-r constant claimed.

A full actual gauge product derivative at one original stored link touches only its finitely many incident actual plaquettes. Keep every untouched Wilson/collar factor EXACTLY in the same physical integrand. Apply the local inequality to each differentiated true occurrence and the elementary finite Cauchy inequality over the genuine incident occurrence roster. This produces only finitely many softened-collar local labels, all of which retain the true original support, raw read geometry and positive-type form. To bound their expectation or integrate them through the original chosen chart one must still register and pay these labels in the genuine existing owner/seed source; no ratio to a separately normalized softened law, independent expectation or free reserve is inferred. This gives an actual numeric donor specifically for the original cutoff-zero derivative obstruction in force/heat/field-equation sources.
