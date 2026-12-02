# Coherent bounded source truncation in the native kinetic frame

This estimate concerns the *source* removed by a local spin cutoff,
not its kinetic-relative commutator. Use \(X\) and the original AP
normalization as in [averaged electric moments](NATIVE_AVERAGED_ELECTRIC_MOMENTS.md).
Let \(C_e\) be uniformly bounded local odd marks on \(O(V)\) links,
with fixed finite overlap in link and Fock support, and finite shift
\(|\Delta\ell_e|\le2\) on their own active-link Peter–Weyl degree.
Put \(P_e=1_{\ell_e\le J}\) and \(D=V^{-1/2}\sum_e(C_e-P_eC_eP_e)\).
Both input and output of a local difference lie in
\(Q_e=1_{\ell_e>J-2}\) by the exact width-two shift, including
unchanged spectator factors. Its squared operator form and its
adjoint's squared form are bounded by \(C Q_e\).
The whole omitted odd sum obeys
\[
 D^\dagger D+DD^\dagger\preceq
 C V^{-1}\sum_e Q_e .
\]
To see this, expand the graded anticommutator: disjoint link and
fermion supports give zero, and Cauchy–Schwarz bounds all finitely
overlapping pairs by the two local squared forms.

The genuine single-link kinetic spin tail gives expectation of the
positive averaged form at most \(C\beta/J^2\), for \(J\) between a
fixed large constant and \(\beta\). The averaged projection is bounded
and all fixed positive powers at least one have expectation of this
same order. For \(a+b=N\), \(p=N/\min(a,b)\ge2\), use the short
arc and trace Araki–Lieb–Thirring on \(X^{\min(a,b)}D\) (or its adjoint
if that arc is on the right), followed by Schatten Hölder for the
other arc. The resulting bound is
\[
 Z^{-1}\|X^a D X^b\|_1
       \le C_\delta(\beta/J^2)^{1/p}
\]
for both arc fractions at least \(\delta>0\); the exponent is \(1/2\)
at midpoint only. This tends to zero uniformly for \(J\) a fixed
fraction of \(\beta\). All projections are defined in the stated
canonical kinetic frame; no factor-centered cutoff is silently
substituted. These are bounded-source errors. They do not control
\(K^{-1/2}[K,D]K^{-1/2}\) at high spins or determine a Ward sign.

## Two-sided gain and the complete omitted-source commutator

Set \(A=V^{-1}\sum_e Q_e\), \(\mu=\omega_X(A)\).
The two squared form bounds show that both \(D(A+\epsilon)^{-1/2}\)
and \((A+\epsilon)^{-1/2}D\) are uniformly bounded.
Three-lines applied to
\((A+\epsilon)^{-z/2}D(A+\epsilon)^{-(1-z)/2}\)
gives the two-sided factorization \(D=A^{1/4}B A^{1/4}\)
with \(\|B\|\le C\), by a weak operator limit as
\(\epsilon\downarrow0\). Now let \(m=\min(a,b)\), \(p=N/m\);
split the extra time from the long arc and apply Schatten Hölder
with both short powers in \(S_p\). Araki--Lieb--Thirring gives
\[
 Z^{-1}\|X^a D X^b\|_1
 \le C[\omega_X(A^{p/4})]^{2/p}
 \le C\,\mu^{\min(1/2,2m/N)}.
\]
The last inequality uses boundedness of \(A\) for \(p/4\ge1\)
and scalar concavity for \(p/4\le1\).

For the original \(a=N/3+O(1)\) clocks, the holomorphic
trace-class sandwich \(X^z D X^{N-z}/Z\) has the same
\(O(\sqrt\mu)\) bound in a disk of radius proportional to \(N\)
around the real points \(a\pm1/2\), with
\(\operatorname{Re}z/N\in[1/4,3/4]\).
Imaginary powers are unitary. Cauchy's derivative estimate and
integration over this unit time step give the **complete**
commutator bound
\[
 Z^{-1}\|X^{a-1/2}[D,X]X^{b-1/2}\|_1
 \le C N^{-1}\sqrt\mu .
\]
It can be transported by the actual canonical polar unitary;
the transported cutoff is not a new factor-centered projection.

This does not estimate the isolated unbounded \(K\)-relative
commutator. In particular an aggregate exponential energy budget
plus a per-link first moment does not force a local squared
spin moment. A translation-invariant abstract link-degree law
with one uniformly located degree of order \(V/\log V\) and
all other degrees zero obeys those kinetic energy budgets
(\(h_\ell=O(\ell\log(1+\ell/\beta))\)), but has averaged squared
\((\ell/\beta)\) of order \(V/(\beta^2\log^2 V)\).
This is a limitation of those budgets, not a claim about
the actual Wilson high-tail law.
