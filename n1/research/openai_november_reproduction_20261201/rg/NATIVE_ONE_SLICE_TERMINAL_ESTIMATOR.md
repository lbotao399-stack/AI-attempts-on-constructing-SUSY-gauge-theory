# A native one-slice adjoint terminal estimator and its physical error gate

The adaptive terminal repair can be used in an exactly normalized
Wilson--Majorana AP pairing when the predictor and retained coefficient
depend on one canonical slice. Here is an explicit local plaquette model,
including the precise spectral weight needed to use its uncorrected mixed
coefficient. It does not identify that model with a terminal predictor
depending on a full retained RG history.

## An original one-slice branch with known prevalence

Choose an oriented plaquette in a native spatial slice and write
\(P=U_e R\), where \(U_e\) is one original pivot link and \(R\) is the
product of the other three. Let \(C=R^{-1}\), \(Q=U_e\), and, from
unchanged \(U\), generate an auxiliary pivot \(V\) with normalized heat
\(\mu_Q(dV)\propto e^{\kappa\langle V,Q\rangle}dV\).
Use the fixed paired caps \(D(C,r)\) centered at \(C,-C\),
with the smooth hybrid and exact backward repair of the preceding notes.
The relative overlap is
\[
 \langle Q,C\rangle=\tfrac12\Re\operatorname{tr}(P),
 \qquad u(Q)=1-\langle Q,C\rangle^2 .
\]
Thus the switch is a gauge-invariant multiplier of this actual slice.
No sign of the pivot is discarded from the kernel. The same construction
is gauge covariant for a native bounded path predictor: if the return
contour has a finite filling with transported plaquette angles
\(\theta_j\), then \(d(P,1)\le\sum_j\theta_j\).

Use the **same native coherent-slice gauge marginal** as in the physical
mean plaquette theorem cited in SCALE_RELEVANT_ORIGINAL_BOUNDARY_CONTACT.
On the admissible isotropic vanishing-mass running trajectory the donor
gives \(\omega(1-\tfrac12\Re\operatorname{tr}P)\le C/\beta\) at each fixed
plaquette. Since \(0\le u\le2(1-\tfrac12\Re\operatorname{tr}P)\), Markov's
inequality in that positive canonical one-slice state implies, for the
event where a fixed smooth switch is identically one,
\[
 \omega({\bf1}_{\{\eta\ne1\}})\le {C\over\beta r^2}.
 \tag{1}
\]
For any fixed number of finite-fill predictors sum these bounds; no
independence in the original measure is presumed. For
\(r^2=L\log(\beta)/\kappa\), \(\kappa\asymp\beta\), the branch is typical
with failure \(O(1/\log\beta)\). For any fixed admissible aperture
\(0<r\ll1\) the failure is \(O(1/\beta)\). The same bounds hold for finite
translations and for a fixed sum of nearby plaquette defects. The mean
plaquette input is only used on its stated vanishing-mass trajectory;
it is not asserted uniformly at a fixed nonzero lower mass cap.

One explicit retained scalar is \(F(V,U)=\chi_1(VR)\), the adjoint
character of the updated plaquette. With \(a_1(\kappa)=I_3(\kappa)/I_1(\kappa)\),
its exact full terminal coefficient is
\[
 E_{\mu_Q}F=a_1(\kappa)\chi_1(QR).
 \tag{2}
\]
Indeed central convolution averages the adjoint representation matrix
of one heat increment to \(a_1 I_3\). Thus its mixed predictor response
is the literal derivative of the native multiplication
\(\chi_1(QR)\) times \(a_1\) at fixed \(\kappa\).
One can replace \(Q\) by a smooth gauge-covariant \(Q(s_1,s_2;U)\) varying
in this slice, freeze \(C(U)\) in the sources, and keep all derivatives
of both kernels and their switch. Equation (2) contains the original
normalization of the conditional heat. It is not a branch approximation
to that normalization.

## Realization in the signed AP trace and a cutoff-sensitive estimate

Let \(Y=A^{1/2}KA^{1/2}\) be the canonical slice transfer and
\(X=K^{1/2}AK^{1/2}\) the kinetic-centered transfer. On the physical
space, \(A\) is positive bounded with bounded inverse at fixed volume,
and \(K\) injective with dense range. Polar decomposition
\(A^{1/2}K^{1/2}=U X^{1/2}\) gives unitary \(U\) and
\(Y=UXU^\dagger\). If \(M\) is a gauge-invariant, bounded local
multiplication on the canonical slice (possibly Fock-matrix-valued),
the actual marked slot is
\[
 K^{1/2}A^{1/2}M A^{1/2}K^{1/2}
   = X^{1/2}\widetilde M X^{1/2},\qquad
 \widetilde M=U^\dagger M U.
\]
Hence all moments of \(M\), its adjoint, and any gauge-invariant
event in that slice can be used in the kinetic trace after conjugating
**the complete mark**. This does not conflate the gauge multiplication
laws of \(Y\) and \(X\).

For the one-slice patch, both the fused conditional expectation and
its restored or raw-hybrid value are gauge-invariant multiplication
functions of the unchanged \(U\). The same is true of their source
derivatives, provided the source parameters enter the conditional marks
and predictors covariantly. Therefore the remainder here is genuinely
a native marked slot; it is not an arbitrary statistic of a frozen
full-history sign. The local affine repair gives exact equality of the
integrated derivatives pointwise on \(U\), including the mixed contact,
both for one pivot and for triangularly generated pivots confined to
this slice.

Write \(E=\partial_{12}(E_\mu F-E_\nu F)\) for the **unrepaired**
error at zero sources, including differentiated normalization. If
\(F\) and its derivatives and the predictor responses are bounded,
the hybrid estimate at fixed \(r\) gives
\[
 \|E\|_\infty\le
 C (1+\kappa+r^{-1})^2 e^{-c\kappa r^2}.
 \tag{3}
\]
More generally suppose \(E\) has norm at most \(e_0\) on good fields
and \(e_1\) everywhere with bad event \(B_0\). In the native physical
state the squared norms obey
\[
 \omega(E^\dagger E),\;\omega(EE^\dagger)
     \le e_0^2+e_1^2\omega({\bf1}_{B_0}),
 \tag{4}
\]
when the bound is pointwise in the canonical gauge variable as here.
For a second actual mark \(J\) with
\(\mathcal M_2(J)=\max\{\omega(J^\dagger J),\omega(JJ^\dagger)\}<\infty\)
(after the proper polar conjugations), one obtains for either directed
thermal arc, \(0<a<N\),
\[
 \left|Z^{-1}\operatorname{Tr}_{\rm phys}
             (T^{N-a}E T^a J)\right|
 \le \sqrt{\mathcal M_2(J)}
          \sqrt{e_0^2+e_1^2\omega({\bf1}_{B_0})},
 \qquad T=Y\ \text{or the conjugated }X .
 \tag{5}
\]
In a transfer eigenbasis, Cauchy--Schwarz pairs the matrix entries of
\(E\) and \(J\) with weights \(\lambda_i^{N-a}\lambda_j^a/Z\).
Weighted scalar Hölder then bounds each squared sum by the geometric
interpolation of its two same-slice quadratic moments, because the two
exterior lengths sum to the **original** \(N\). The argument extends
through finite spectral cutoffs for a reader with the two finite
moments. It does not grant unheated moments to an unbounded current
whose known estimates require kinetic slabs. In such a use, the
corresponding original reflected weighted norm must be proved.

## The precise relative-scale condition and limitations

Let \(W_N\) be the original correctly signed current determinant and
let \(w_N>0\) be an independently established lower bound on
\(|W_N|\) on the actual region being used. A sufficient condition
to drop a single derivative remainder to \(o(|W_N|)\) in such a
pairing is
\[
 \mathcal M_2(J)(e_0^2+e_1^2\omega(B_0))=o(w_N^2).
 \tag{6}
\]
If a physical normalization requires \(N\) times this ratio to vanish,
the right side in (6) is \(o(w_N^2/N^2)\). For finitely many original
pairs sum their errors, and coefficients multiplying the pairings
in an actual determinant must be kept with their original normalization.
An unsigned bare-reference current scale cannot replace \(w_N\).

At a fixed aperture with \(\kappa=\kappa_0\log N\), (3) allows
\(O((\log N)^2 N^{-c\kappa_0r^2})\) absolute paired error for bounded
readers. This is a fixed exponent determined by the actual conditional
heat and allowed radius, not an arbitrary polynomial gain at
\(\kappa_0\) fixed. The vanishing radius
\(r^2=L\log(\beta)/\kappa\) instead supports arbitrary fixed inverse
powers of \(\beta\) by changing \(L\), not inverse powers of \(N\).
And a **forced** cap with only (1) cannot be dropped indiscriminately:
a bad-predictor coefficient of order one costs at best the square root
of its bad mass under (5), far above a generic physical-scale target.
Use adaptive exact fallback or the fused exact repair to avoid this.
These results supply a normalized finite-patch estimator and a
concrete sufficient scale condition, not a certified physical
Wronskian denominator, a full-history stress remainder, or a score
increase.

## An exact signed mixed scalar response on this patch

The local model also has a nonzero mixed response in the actual
native normalization. At fixed slice field in the terminal heat
choose \(Q(s,t)=\exp((s+t)t_a)Q\), \(t_a=i\sigma_a/2\),
and sum the three diagonal mixed responses at zero sources.
An individual axis is gauge covariant as a color component;
the complete contraction is a scalar because the adjoint
change of basis is orthogonal. Since these are exactly the
left Casimir derivatives of (2), with adjoint Casimir two,
\[
 \sum_{a=1}^3 \partial_s\partial_t
       E_{\mu_{Q(s,t)}}\chi_1(VR)\big|_{s=t=0}
       =-2a_1(\kappa)\chi_1(P).
\]
With the original gauge marginal,
\(0\le 3-\chi_1(P)=4(1-q_P^2)\le8(1-q_P)\),
and \(a_1=1+O(\kappa^{-1})\) by the radial heat estimate.
Consequently the actual signed normalized scalar response is
\(-6+O(\beta^{-1}+\kappa^{-1})\), hence strictly negative for
large \(N\). Here only the conditional terminal source varies;
the action and the original AP partition do not. The mixed
branch repair exactly reproduces this scalar contact. This is
an explicit finite one-slice scalar check on the terminal
estimator, **not** an original gluino/current mass derivative
or a substitute for any original Wronskian leaf.
