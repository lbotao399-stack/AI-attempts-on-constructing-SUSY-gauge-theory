# Cutoff accounting and two routes that do not close the general problem

All main sources in this note are pinned to
e071c72aa4c73ff5faa50a160e38365ca1f70cc9. The new actual two-time theorem
and its precise source family are in proof.md. This note separates its
physical-radius consequence from a failure of two broader proof attempts.

## 1. Spatial smearing and a local density are different original sources

Keep \(\lambda_{\rm phys}=a^{-3/2}\lambda\).
For a fixed-time transported physical field,
\[
 \Lambda_{f,a}
 =a^3\sum_x f(ax)O_x\lambda_{\rm phys}(x)
 =a^{3/2}\sum_x f(ax)O_x\lambda(x),
\quad s_{f,a}=a^3\sum_x f(ax)^2.
\tag{1}
\]
The scalar \(Q_{f,a}=-\Lambda_{f,a}^TC\Lambda_{f,a}/2\) contains TWO spatial
integrals. Its positive coherent source kernel has six eigenvalues \(s_{f,a}\).
The entire original field is still integrated. This is the prior same-slice
kernel of spatial_kernel_sources.md, now used in the genuine two-time
source of proof.md.

If \(s_{f,a},s_{g,a},c_a\) are uniformly bounded, the new coupled source
\(C_a Q_{f,a}(t)Q_{g,a}(s)\) admits
\[
 \rho_0=\frac{(1-1/2592)^2}{72\,C_0S_fS_g},
 \qquad \|N_W/F\|_{\rho_0}\le4B .
\tag{2}
\]
This is a cutoff-independent bound on its original signed normalized
coefficients. It is uniform also for fixed positive physical time separation:
the ordered thermal proof has no loss from the number of intervening slices.

By contrast the LOCAL mass density \(M_{\rm phys}(x)=a^{-3}M_x\),
\(M_x=-\lambda_x^TC\lambda_x/2\), has one spatial integral:
\[
 a^3\sum_x f(ax)M_{\rm phys}(x)=\sum_x f(ax)M_x.
\tag{3}
\]
The local coherent kernel has six modes at EVERY marked spatial site.
For a nonnegative profile its fiber source-map norm at fixed gauge links is
\(\operatorname{Tr}(B_m^{-1}\Delta_f)\); taking the gauge supremum and using
the prior exact metric gives
\[
 \frac6{m+7}\sum_xf(ax)
 \le\|{\cal S}(\sum_x f(ax)M_x)\|
 \le\frac6{m+1}\sum_xf(ax).
\tag{4}
\]
For a fixed nonzero nonnegative regular physical profile, this is of order
\(a^{-3}\).
For the uniform torus profile the physical-space version, including
a gauge-invariant maximizing section, is already proved in
canonical_source_metric_20261125/proof.md (12)–(14).
We credit that earlier obstruction; it is not a new P06 result.

## 2. New quantitative two-time envelope asymptotic

Take the full local mass on a spatial torus of fixed side \(R\),
\[
 Q_t=\sum_x M_x(t),\quad Q_s=\sum_xM_x(s),\quad
 q=6V_s=6(R/a)^3,\quad P=C(U_t,U_s)Q_tQ_s .
\]
The prior scalar-kernel coefficient theorem, with the \(q\)-dimensional
identity source matrix, gives
\[
 \|{\cal S}(Q_t^k)\|\le k!{q\choose k}(1+m)^{-k},\quad0\le k\le q.
\]
Combine the two endpoints using the new collective trace bound.
The resulting complete sufficient envelope is
\[
 G_q(u)=\sum_{k=0}^q k!{q\choose k}^{\!2}u^k,
 \qquad u=\frac{\rho c}{(1+m)^2}.
\tag{5}
\]
It keeps all \(12V_s\) original Majorana variables at each endpoint and
their fully saturated degree \(q\). This is a majorant; no assertion is
made that the thermal trace attains all these bounds.

The elementary bounds are
\[
 1+q^2u\le G_q(u)\le e^{q^2u}.
\tag{6}
\]
More precisely, with \(z\ge0\),
\[
 \boxed{0\le e^z-G_q(z/q^2)\le z^2e^z/q.}
\tag{7}
\]
To prove this, write its coefficient ratio as
\[
 k!{q\choose k}^{2}q^{-2k}
   =\frac1{k!}\prod_{r=0}^{k-1}(1-r/q)^2.
\]
For \(k\le q\), the deficit of the product from one is at most
\(\sum_{r<k}2r/q=k(k-1)/q\).
For \(k>q\), the missing exponential coefficient obeys the same estimate
since \(k(k-1)/q\ge1\). Summing
\(k(k-1)z^k/k!=z^2e^z\) proves (7).

Let \(u_q^*\) be the unique positive solution of \(G_q(u)=2\).
For \(q\ge6\),
\[
 \boxed{\log2\le q^2u_q^*\le\log2+1/q.}
\tag{8}
\]
The lower bound follows from (6).
For the upper bound put \(z=\log2+1/q\). Since \(\log2<7/10\) and
\(q\ge6\), one has
\(z^2(1+1/q)\le(7/10+1/6)^2(7/6)=1183/1350<1\). Thus
\[
 e^{1/q}(1-z^2/q)
 \ge(1+1/q)(1-z^2/q)
 =1+q^{-1}[1-z^2(1+1/q)]>1 .
\]
Equation (7) therefore gives \(G_q(z/q^2)>2\).
The strict safe radius is below the threshold
\[
 \rho_q^*
 =\frac{(1+m)^2}{c q^2}
       [\log2+\epsilon_q],\qquad0\le\epsilon_q\le1/q .
\tag{9}
\]
For \(C=1\), hence \(c=1\), or for a fixed positive \(c\), this complete
coefficient-envelope method has radius \(\Theta(a^6)\) at fixed physical
\(R\), with an explicit error. A cutoff-dependent \(c_a\) must retain its
explicit factor in (9).
Time separation does not repair the loss in this method.

**What this does not prove:** (9) is not a location of actual zeros of
\(E_m e^{zP}\), not a lower bound on its true coefficients, and not a
failure of the original physical C14 hierarchy. It identifies exactly
why the successful uniform radius for (1) cannot be assigned to (3).
A source counterterm, connected cancellation, or a different thermal
estimate must be proved for the local observable, rather than inferred
from the finite-rank source.

The full spacetime LOCAL mass smear likewise has coefficients \(a f(ax)\);
its literal trace budget is \(6a^{-3}(a^4\sum_x|f(ax)|)\), as already
proved in the prior spatial-kernel note (18). No vacuum subtraction
or field renormalization has been silently added here.

## 3. First attempted general route: sum the existing fixed-degree bounds

The main file
n1/research/stage45_wilson_signed_magnetic_20261128/signed_two_slice_polynomial_marks.md
already proves volume-uniform fixed-degree thermal estimates for actual
adjacent-slice gauge polynomials, with aligned coherent halves. It preserves
the original signed physical denominator and is prior evidence.

Its supplier signed_closed_flux_capping.md (9) gives, for \(X=\nu/\beta\)
above a fixed threshold and homogeneous mass in a compact signed interval,
\[
 {\mathbb P}_m(X\ge v)
 \le C_J e^{-c_J\beta v\log v}
       +\frac{C_J}{\beta}e^{-c_J(\log v)^2}.
\tag{10}
\]
The law here is the positive irrep law of the original physical thermal
state. It is not an absolute-Pfaffian gauge replacement.

Layer-cake integration of the SECOND TERM in this available upper bound
produces
\[
 \frac{C_Jp}{\beta}
 \int_{v_0}^{\infty} v^{p-1}e^{-c_J(\log v)^2}\,dv
 =
 \frac{C_Jp}{\beta}e^{p^2/(4c_J)}
 \int_{\log v_0}^{\infty}
     e^{-c_J(y-p/(2c_J))^2}\,dy .
\tag{11}
\]
The last integral tends to \(\sqrt{\pi/c_J}\) as \(p\) increases.
Thus this explicit moment-MAJORANT expression has growth
\(p e^{p^2/(4c_J)}/\beta\).
Even before adding degree-dependent band constants, substituting degrees
proportional to \(k\) into this expression and summing
\(\sum_k\rho^k M_{dk}/k!\) has zero positive convergence radius.

This is failure to sum the supplied estimate, not a claim that any
actual physical exponential moment diverges. Every finite-degree theorem
remains intact. A sharper local exponential estimate on the same signed
mass domain, or cancellations in the actual coefficient, could succeed.

The nearby signed_electric_exponential_mark.md gives another exponential
estimate with an explicit cost from the total negative-mass displacement.
It cannot silently be called volume uniform on a homogeneous negative-mass
window. That displacement and any ensuing denominator comparison must
be paid, or replaced by an actual local same-measure estimate.

## 4. Independent contact obstruction on the real Wilson convolution

There is a second issue even if a better moment tail is found. For the
actual gauge kernel and its source mark define
\[
 K_f(U,V)=f(U^{-1}V)K(U,V),\qquad
 H_f=K^{-1/2}K_fK^{-1/2}.
\]
The true order-\(k\) source contact is \(H_{f^k}\), not \(H_f^k\).

This difference can be shown WITHOUT an auxiliary finite transfer.
On one original SU(2) Wilson link let
\(\tau(U)=\tfrac12\operatorname{tr}_2U\), and
\(A(\beta)=\int e^{\beta\tau(U)}dU\).
The common factor \(e^{-\beta}\) in the original Wilson kernel cancels
in its eigenvalue ratios. On the trivial irrep,
\[
 H_\tau=A'/A,\qquad H_{\tau^2}=A''/A,
\quad
 H_{\tau^2}-H_\tau^2
 =\operatorname{Var}_{e^{\beta\tau}dU/A}(\tau)>0 .
\tag{12}
\]
The variance is strictly positive for every finite \(\beta>0\), since
the original positive Wilson density has full Haar support and \(\tau\)
is nonconstant. This is an exact Wilson kinetic-source identity; it is
not a statement that the full signed interacting state's variance is
positive.

The exact Haar moments are
\(\int\tau^{2k}dU=(2k)!/[4^k k!(k+1)!]\), with odd moments zero.
For \(z=\beta^2/4\), set
\(S_d(z)=\sum_{k\ge0}z^k/[k!(k+d)!]\).
Then
\[
 A=S_1,\qquad A'=(\beta/2)S_2,\qquad
 A''=S_2/2+(\beta^2/4)S_3.
\tag{13}
\]
At \(\beta=4\), verify.py uses rational finite sums and a geometric bound
on the positive tails to certify the variance in (12) is greater than
\(1/16\). No floating Bessel evaluation is used.

The earlier high-spin failure of uniform kinetic relative domination is
already in
n1/research/shaoyang-verified-evidence-20261126/C14/c14_original_temporal_plaquette_kinetic_mark.md.
It is not claimed as a new P06 result. Equation (12) identifies a separate
contact that an all-degree extension must retain.

## 5. Exact remaining supplier

The successful proof uses separately gauge-invariant scalar features on
each of TWO active slices, complete contact maps, and one physical thermal
trace. Its cutoff-uniform example has the literal physical normalization
(1). Generic colored temporal dressings cannot use this factorization
term by term, because those factors need not preserve the physical space.

A broader result needs bounds on the actual grouped source contacts
\(H_{P^\alpha}\), together with their complete endpoint Majorana insertions,
that can be summed on a common physical source radius and the same signed
mass domain. A concrete sufficient supplier is the following. Let
\({\cal H}_{k,a}\) be the EXACT grouped \(k\)-fold contact, including both
coherent endpoint halves and the literal physical scaling, and
\(\varrho_a=T_a^{N_t}/Z_{m,a}\). For the Schatten exponents required by the
declared ordered time gaps, prove
\[
 \sup_{a,\,m,\,V}
 \sum_{k\ge0}\frac{\rho_0^k}{k!}
 \max\left\{
  (\operatorname{Tr}_{\rm phys}\varrho_a|{\cal H}_{k,a}|^p)^{1/p},
  (\operatorname{Tr}_{\rm phys}\varrho_a|{\cal H}_{k,a}^\dagger|^p)^{1/p}
 \right\}<\infty
\]
for one \(\rho_0>0\), with the analogous mixed-contact sums when several
source tags occur. The existing signed thermal Schatten endpoint estimate
then converts these into ordered coefficient bounds; an increment below
one is needed for the same-radius normalized quotient.
Controlling \({\cal H}_{1,a}\) alone or fixing every degree separately
does not supply this quantity.

Physical curvature carries the literal factor \(a^{-2}\) per clover;
canonical current factors such as \(1/g\) must also be retained.
Two current insertions can therefore still carry \(a^{-4}/g^2\) in a
supremum budget. The bounded bare-plaquette family is not the entire
physically rescaled current family. The actual retained conditional
history/source norm, tuned trajectory, and local-composite renormalization
remain separate suppliers, with no score or ownership change.
