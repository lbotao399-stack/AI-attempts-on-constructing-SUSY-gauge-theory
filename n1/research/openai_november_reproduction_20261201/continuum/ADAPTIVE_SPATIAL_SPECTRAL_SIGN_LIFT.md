# An adaptive spatial rank lift for the original signed Wilson vacuum

**Result.** On the original finite adjoint \(SU(2)\) Wilson–Majorana
thermal torus, for \(m=-a\), \(0<a\le1/2592\), and the actual
signed normalization \(Z_m\), there is an all-field comparison
\[
 \boxed{\log(Z_{\rm abs}(m)/Z_m)\le C[Na+N^4a^{5/2}].}
\]
At \(m=-b/\beta\) with fixed \(b>0\) this is an
\(O(N^4/\beta^{5/2}+N/\beta)\) bound, improving the
\(O(N^4\beta^{-3/2}(1+\log\beta)^2)\) bound in the
[#53 anchored sign comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/work/27-october-ym-majorana/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_anchored_normalization.md)
in its vacuum volume power. It is still extensive; it does not
show a polynomial ratio or a nonzero near-pole propagator.
Fixed original source degree \(2k\) also has the bound
\(Z_{F_k}/Z_m\le (C/a^3)^k\exp[C(Na+N^4a^{5/2})]\), uniformly in the allowed degree.
The results keep the original electric and magnetic clover rows
by using their actual deterministic row norms. No replacement of
the original Pfaffian in the asserted observables or score claim.

The choice of lift differs from a random set of bad columns.
It uses a gauge-covariant low-rank projection defined **on each
same spatial slice only**, so its shape can adapt to the gauge
field with no union bound, no probabilistic selection assumption,
and no hidden orientation defect in the lift ensemble.

## 1. The adaptive projection and its deterministic rank

On each spatial slice, let
\[
 W_{\rm sp}=\sum_{i=1}^3 (I-(\mathcal T_i+\mathcal T_i^\dagger)/2)
\]
on the adjoint spatial-color Hilbert space, without spin factors.
Spatial unitary transports are the same as in the actual Wilson
stencil. Let \(P_s=\mathbf1_{[0,2a)}(W_{\rm sp,s})\), and form P
on the full spacetime Hilbert space with spin identity on each
slice. The projection is measurable, real in the original adjoint
basis, and equivariant under site gauge transformations. It
commutes with the charge and spin factors. The jump of a spectral
projection causes no difficulty for a bounded measurable
multiplication operator on the canonical slice.

Its one-slice spatial-color rank obeys
\[
 r_s\le C[1+N^3a^{3/2}]
\]
on every gauge field. Indeed \(\operatorname{Tr}e^{-uW_{\rm sp,s}}\)
is bounded by three times the scalar trace, by expanding the
adjacency exponential in walks and taking the absolute trace of
each unitary color transporter. The product one-dimensional
scalar heat diagonal is \(O(u^{-3/2}+N^{-3})\) for \(u\ge1\), by
the discrete Fourier grid and a Gaussian sum for each centered
momentum. Taking \(u=(2a)^{-1}\) proves the count via the spectral
theorem. This is a rank bound, not a claim that individual modes
are spatially localized.

## 2. Pointwise Pfaffian and cofactor majorization

At fixed gauge field the exact original \(\operatorname{Re}D_m\)
is \(W_{\rm sp}+W_{\rm time}-aI\), with
\(W_{\rm time}\succeq0\) even with its AP seam. Thus
\[
 \operatorname{Re}D_m\succeq aI-2aP .
\]
Write \(E=1-P\) and eliminate \(D_{EE}\), which is uniformly
accretive with gap a. In real orthonormal coordinates respecting
the spin identity, the normalized oriented fast Pfaffian is
positive by continuation to a large positive mass with E held
fixed. The exact coarse Schur Q on P satisfies
\(\operatorname{Re}Q\succeq-a I_P\): for each x use its harmonic
extension \(y=-D_{EE}^{-1}D_{EP}x\), and pair the full original
form with \((x,y)\). The lower form bound gives
\(\operatorname{Re}\langle x,Q x\rangle\ge -a\|x\|^2+a\|y\|^2\).
These moving spatial bases are used **only pointwise**; the
normalized charge-Pfaffian quotient is basis independent.

Now add \(2aP\) to the **fine** Wilson kernel. Its actual
Schur is \(Q+2aI_P\), with unchanged fast factor.
This lifted fine matrix is accretive with gap a, so its original
orientation \(p_{\mathrm{lift}}\) is positive on every field.
For the residual Schur the shift is scalar, and
\[
 (Q+2aI)^\dagger(Q+2aI)-Q^\dagger Q
 =2a(Q^\dagger+Q)+4a^2 I\succeq0.
\]
Therefore every ordered singular value of Q is no greater than
its lifted counterpart. Taking the square root of the determinant
and restoring the common positive eliminated factor yields
\(|p_m(U)|\le p_{\mathrm{lift}}(U)\) on the **whole** original
integration domain, also at singular Q. Direct comparison of
singular values before eliminating E is not needed, and would
generally be false for a nonscalar fine shift.

For completeness this also bounds every fixed original source
comass. In the \(\eta\)-polynomial a fast-contracted pair costs
at most \(a^{-1}\), and the shifted slow row has norm at most
\((1+C/a)\) times its original unit norm. For r slow pairs the
undivided skew-Schur comass is at most
\(a^{-r}\operatorname{Pf}_{\rm norm}(Q+2aI)\).
This follows from skew Takagi form: the degree \(2r\) comass
is bounded by the product of the largest retained paired singular
values, which are dominated by the lifted ones, while every
removed lifted singular value is at least a. The source Schur
expansion of a degree \(2k\) mark sums over r slow pairs and
\(k-r\) actual fast contacts. For each specified subset of the 2k rows the fast Pfaffian costs
only \(a^{-(k-r)}\) by Hadamard, not a Wick-pairing factorial.
The total number of subsets is at most \(2^{2k}\), so the
constant is geometric in k uniformly up to full degree. Its bound is
\[
 F_k(D_m;U)\le (C/a^3)^k p_{\mathrm{lift}}(U).
\]
This proof does not use \(D_m^{-1}\), and is valid for gauge-dependent
rows with a pointwise deterministic norm bound, including all
parallel-transported clover rows. The lifted kernel is solely a
comparison; derivatives of P with respect to gauge fields or
stress are not silently interpreted as original source contacts.

## 3. Native positive transfer compares the actual denominators

The modified action adds the spin-scalar Hermitian mass matrix
\(2aP_s(U)\) within each spatial time slice. It can be used in the
original Wilson canonical coherent measure without adding fields.
To check this, use the original canonical slice formula
\(F=e^R M_B e^{R^\dagger}\), \(M_B=\det B\,\Gamma(B^{-1})\),
with \(B=(1+m)I+W_{\rm sp}\) on the two canonical spin copies,
and the mass-independent oriented spatial pure-pair exponent R.
The original AP trace and kinetic gauge convolution are unchanged.
The modification replaces only B by \(B+2aP_s\). This statement
follows directly by adding the spin-identity mass to the diagonal
coherent \(\bar z Bz\) term, while the spatial Clifford pairing
and temporal coherent overlap are untouched. No site-diagonality
is used in the finite coherent Gaussian identity; reality and
gauge covariance of the added spatial kernel keep the same
Gauss subspace and Majorana convention. One can first use
measurable spectral approximants if desired. In fact \(B\) and
\(P_s\) commute for each gauge configuration.

Set \(\alpha=1-1/2592\). In a common orthonormal one-particle
eigenbasis the changed occupation factors of \(M_B\) are products
of unoccupied eigenvalues. At most \(2r_s\) one-particle eigenvalues
change, each by a factor between 1 and \(1+2a/\alpha\). This gives
the pointwise full-Fock operator order, including all occupations,
\[
 F\preceq F_{\mathrm{lift}}\preceq
    (1+2a/\alpha)^{2r_*}F,\qquad
 r_*=\sup_{s,U} r_s.
\]
Apply the unchanged spatial Wilson multiplication and kinetic
square-root congruence, and project to the actual physical
joint Hilbert space. In that frame
\(L\preceq L_{\mathrm{lift}}\preceq
(1+2a/\alpha)^{2r_*}L\), with both operators positive. The same
adaptive rule is applied in every original time slice, so the
actual thermal normalizers are
\(Z_m=\operatorname{Tr}_{\rm phys}L^N\) and
\(Z_{\mathrm{lift}}=\operatorname{Tr}_{\rm phys}L_{\mathrm{lift}}^N\).
Eigenvalue min–max gives
\[
 \frac{Z_{\mathrm{lift}}}{Z_m}
 \le(1+2a/\alpha)^{2Nr_*}
 \le \exp[C(Na+N^4a^{5/2})].
\]
No operator ordering for noncommuting powers and no assumption
on the sign of the original p is used. Because the lift is
globally nonnegative, its **signed** partition really dominates
the original absolute source coefficients. In particular the
complement sign defect of the local-column route is absent for
this chosen bounded-rank adaptive lift; it has been cured
pointwise, at the stated volume cost.

## 4. Exact comparison to the missing physical scales

This is the true original normalized upper bound across the fixed
logarithmic pole coefficient (or any other fixed negative \(b\)
in the stated cap for large N). Combined with the earlier high
cofactor Chebyshev kernel at graph distance d it gives
\(C_{J,L}\eta^{-1}\exp[-c\eta d+C(Na+N^4a^{5/2})]\). For
\(d\sim N\), \(\eta\to0\), this remains insufficient because of the
volume term. It may improve density-based spectral tail estimates.
There is no small-support conditional version stated, no claim
of typical positivity, and no claim of supersymmetric
reconstruction. The finite measure comparison is nonetheless
strictly better at this known normalization gate.

## 5. Improved polynomial-threshold singular-pair count at the actual mass

Let \(n_u\) be the original paired singular-value count at level
\(u\). The exact Takagi comass identity yields
\[
 F_k\mathbf1_{n_u\ge k+j}\le u^j F_{k+j}.
\]
Indeed the dropped \(j\) factors from the highest-paired singular
product all lie among values at most \(u\) when at least \(k+j\)
pairs lie there. This holds at kernels (undivided comasses).
If \(k+j\) exceeds the number of all pairs the event is empty.
Consequently
\[
 \frac{\int F_k\,\mathbf1_{n_u\ge k+j}e^{-S_W}}{Z_m}
 \le (C/a^3)^k(Cu/a^3)^j\exp[C(Na+Va^{5/2})].
\]
For fixed \(k\), \(a=b/\beta\), \(u=N^{-p}\) with \(p>0\), and
\(\beta=(4/K)\log N\), choose
\(j\asymp_{b,p,K} V\beta^{-7/2}\) with a sufficiently large
prefactor (plus a harmless smaller-order allowance for \(Na\)).
The normalized event has an exponentially small upper bound at
speed \(V\beta^{-5/2}\). Also \(Z_{F_k}\ge\Lambda^{-k}Z_m\),
since each original paired singular amplitude is at most a
constant \(\Lambda\), and the trivially continued inequality
\(F_k\ge\Lambda^{-k}|p|\) holds across zeros. Thus in the actual
positive comass law
\[
 \mathbb E_{F_k}n_{N^{-p}}
 \le k+C_{b,p,K,k}V\beta^{-7/2}.
\]
This improves the logarithmic volume density of that particular
polynomial-scale low-rank count, not its reduction to finitely
many pairs or a fixed-support near-pole signed correlator.

## 6. Exact physical distribution reduction via a soft optimal form lift

For the vacuum comparison only, the allowance can be made locally
weighted without a hard rank or a uniform cutoff. On each spatial
slice choose \(V_s=2(a-W_{\rm sp})_+\), and let V be the
corresponding spin-scalar full time-slice diagonal operator.
The fine lifted real part is nonnegative:
\(\operatorname{Re}(D_m+V)\succeq |W_{\rm sp}-a|+W_{\rm time}\).
To prove the determinant modulus comparison, add
\(\epsilon I\) temporarily to each original fine kernel and
eliminate the complement of \(P=\mathbf1_{[0,a)}(W_{\rm sp})\).
It is accretive with gap \(\epsilon\), while the low Schur obeys
\(\operatorname{Re}Q\succeq-V/2\) on P by the same harmonic
extension. On that finite range V is strictly positive.
Congruence by \(V^{-1/2}\) turns the low lift into
\(\widetilde Q\longmapsto\widetilde Q+I\), with
\(\operatorname{Re}\widetilde Q\succeq-I/2\). The same difference
of squared singular forms is now positive. Its determinant
comparison survives undoing the congruence and taking
\(\epsilon\downarrow0\). Thus \(|p_m|\le p_{\rm soft}\)
pointwise on the entire original field space. The soft lift
may itself be singular in this limit; no source-comass gap
is asserted for it.

Define the actual same-slice **positive random variable**
\[
 \Xi(U)=2\operatorname{Tr}_{\rm space,color}
  \log\!\left(1+\frac{2(a-W_{\rm sp}(U))_+}
                     {1-a+W_{\rm sp}(U)}\right).
\]
The full coherent occupation factor yields
\(F_{\rm soft}(U)\preceq e^{\Xi(U)}F(U)\); this uses exactly
the product of all changed one-particle eigenvalues with
two spin copies and not a worst-case rank exponent.
Since \(e^\Xi\) is gauge multiplication, it commutes with A.
With \(T=A^{1/2}KA^{1/2}\), the upper comparison transfer has
the nonzero spectrum of \(e^{\Xi/2}T e^{\Xi/2}\).
Eigenvalue min–max and the Araki–Lieb–Thirring inequality
give the exact reduction
\[
 \boxed{\displaystyle
  \frac{Z_{\rm abs}}{Z_m}\le
  \frac{Z_{\rm soft}}{Z_m}\le
     \frac{\operatorname{Tr}_{\rm phys}(e^{N\Xi}T^N)}
          {\operatorname{Tr}_{\rm phys}T^N}.
 }
\]
This bound uses the original same-mass **positive one-slice law**
of the signed thermal trace. If one only uses the diamagnetic
rank bound it reproduces the earlier power. An improved estimate
would now be a large-deviation bound for the spatial low
magnetic Laplacian deficit under that physical marginal,
with the actual exponential weight \(N\Xi\). The heuristic
spatial Maxwell edge (not used in the bound) \(8G_4(0)\) lies below the full Dirac
threshold \(b_{\rm pole}\); fixed-box spatial convergence
cannot by itself make this deficit rare at the target mass.
