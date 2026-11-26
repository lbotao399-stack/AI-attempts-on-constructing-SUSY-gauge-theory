# Complete terminal sources after the ultraviolet integrations

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, source subagent
`/root/quartic`. 24 November 2026. Task and immutable input:
`work_packet.md`. Independent AI review is required.

This is an all-degree finite-terminal theorem with explicit input tests.
The reference normalizer is proved in
[terminal_reference_normalization.md](terminal_reference_normalization.md),
including its application to the actual all-depth positive gauge reference
and the full physical repeated-free Majorana matrix. The complete remaining
interacting density and original-source dictionary are inputs here.
Their ultraviolet-uniform bounds are not inferred from the theorem.

## 1. The terminal coefficient functional, including singular fibers

Use exactly the terminal data of the cited normalizer. There are \(12V=2n\)
Majorana coordinates. The full quadratic reference is
\[
\exp\!\left[-S_j^+(U)/g^2
-\tfrac12\lambda^TC(D_j^{\rm cov}(U)+mI)\lambda\right].
\]
Its original oriented Berezin integral is \(Z_{\rm ref}\), and
its scalar gauge integral is \(Z_{\rm gauge}\). The theorem proves
\[
Z_{\rm ref}\ge z Z_{\rm gauge},\qquad
z=\tfrac12p_{\rm flat}t^d,\qquad
\|D_j^{\rm cov}+mI\|\le M.                                    \tag{1}
\]
All constants in (1) are explicitly defined in that theorem and independent
of the ultraviolet/free-family depth.

For a polynomial in all terminal fields and all original external
Grassmann generators, use the complete exterior decomposition norm of C10,
with terminal fermion row radius
\[
h=M^{-1/2}
\]
and the original prescribed positive external radii. Its complete
canonical coefficient norm is an admissible stronger input. Take the
compact gauge supremum before the coefficient sum or use coefficientwise
compact suprema, as required by the existing norm.

A complementary Pfaffian on \(2n-r\) complete coordinates has comass at
most \(M^{n-r/2}\). This is the product bound on its complete paired
singular values and extends polynomially through every zero. Applying it
to every wedge in a decomposition gives, coefficientwise in the external
generators,
\[
\left\|\int d_C\lambda\,
e^{-\lambda^TC(D_j^{\rm cov}+mI)\lambda/2}P(U,\lambda;\eta)
\right\|_{\eta}
\le M^n\|P(U,\lambda;\eta)\|_{h,\eta}.                          \tag{2}
\]
The estimate includes \(r=0\), every complementary minor, and full
saturation \(r=2n\). No physical inverse is used.
Commuting composite-source marks may also be included, using their complete
absolute Taylor-coefficient norm at prescribed radii. Absolute convergence
then proves the same inequality coefficientwise. They are not replaced by
linear Majorana source rows.

## 2. A signed normalizer for the complete interacting output

Suppose the exact ultraviolet-integrated terminal functional has the
form
\[
\int dU\,d_C\lambda\,
e^{-S_j^+/g^2-\lambda^TC(D_j^{\rm cov}+mI)\lambda/2}
e^{V_j(U,\lambda)}P_j(U,\lambda;\eta),                         \tag{3}
\]
with \(P_j(U,\lambda;0)=1\). Every original-source coefficient and every
source-free scalar correction belongs in (3). In particular the scalar
difference from \(S_j^+\), including any factor \(g^{-2}\), is part of
\(V_j\). The opposite fermion stabilizer has already canceled exactly in
the quadratic reference and must not be counted a second time.
An exactly recorded field-independent vacuum constant may be factored
outside (3); it multiplies the empty coefficient and every source
coefficient identically, and cancels only after the physical normalization.
No field-dependent scalar correction can be removed by that operation.

Assume
\[
\|V_j\|_{h,{\rm compact}}\le v,\qquad
\|P_j\|_{h,\eta,{\rm compact}}\le B_{\rm source}.                \tag{4}
\]
For a complete local representation with rooted coefficient norm at most
\(\epsilon\), one may take \(v\le V\epsilon\): every nonempty support
is counted at least once by the sum over terminal roots.

Set the explicit reference integration constant
\[
A_{\rm terminal}=M^n/z
     =2M^np_{\rm flat}^{-1}t^{-d}.                            \tag{5}
\]
Submultiplicativity and the full exponential series imply
\[
\left|\frac{Z_{\rm phys}}{Z_{\rm ref}}-1\right|
\le A_{\rm terminal}(e^v-1).                                 \tag{6}
\]
Hence the quantitative input test
\[
\boxed{\quad
v\le\log\left(1+\frac1{2A_{\rm terminal}}\right)
\quad}                                                       \tag{7}
\]
gives \(Z_{\rm phys}\ge Z_{\rm ref}/2>0\) for real physical inputs.
For complex analytic perturbations the same estimate gives a zero-free
disk and the corresponding analytic inverse normalizer.

The complete normalized original-source polynomial then satisfies
\[
\boxed{\quad
\left\|\frac{Z_{\rm phys}(\eta)}{Z_{\rm phys}(0)}\right\|_\eta
\le2A_{\rm terminal}e^v B_{\rm source}.
\quad}                                                       \tag{8}
\]
This is a bound on every coefficient at once. The empty coefficient is
exactly one. Gauge spectators with arbitrary joint dependence on the
terminal gauge field cost their actual compact supremum. A spectator
depending on integrated ultraviolet variables must instead be transported
in the exact \(P_j\); its terminal bound cannot be assumed.

Equation (8) takes the complete ultraviolet integrations before absolute
coefficient norms. It contains no comparison between the ultraviolet
absolute Pfaffian and its signed physical partition.

There is also a version requiring no full compact logarithm or
factorization of the density. Replace \(e^{V_j}P_j\) in (3) by its exact
complete polynomial \(R_j(U,\lambda;\eta)\). If
\[
\|R_j(\cdot;0)-1\|_{h,{\rm compact}}\le\frac1{2A_{\rm terminal}},
\qquad
\|R_j\|_{h,\eta,{\rm compact}}\le B_R ,
\]
the same proof gives
\[
Z_{\rm phys}\ge Z_{\rm ref}/2,\qquad
\|Z_{\rm phys}(\eta)/Z_{\rm phys}(0)\|_\eta
                         \le2A_{\rm terminal}B_R.              \tag{8a}
\]
Thus the exact output of a complete activity expansion can be tested
directly, even before constructing a logarithm on the entire compact
domain. In (11) below its radius-two bound replaces \(e^{v_2}B_2\).

## 3. Compatibility with the actual C10 reference

The previous result is not a redefinition of the frozen joint norm.
Here is an explicit conversion back to its actual reference
\(\pi_j(U)dU\,d\gamma_0(\lambda)\), with
\[
d\gamma_0=2^{-n}d_C\lambda\,e^{-\lambda^TC\lambda}.
\]
Assume the final normalized gauge kernel has a fixed positive width
\(g_{\rm last}\), bounded away from zero along the ultraviolet sequence.
The exact last-kernel bound gives
\[
\pi_j(U)\ge e^{-32V/g_{\rm last}^2}.                            \tag{9}
\]
It follows directly because the ratio of its density at any two terminal
fields is at most \(e^{32V/g_{\rm last}^2}\), and its integral is one.
The denominator of the normalized kernel is independent of its terminal
argument. This is the actual correlated reference marginal, not product
Haar measure.

Suppose in addition the complete terminal radius-two bounds are
\[
\|V_j\|_{2,{\rm compact}}\le v_2,\qquad
\|P_j\|_{2,\eta,{\rm compact}}\le B_2.                          \tag{10}
\]
They may be larger than (4), but must be ultraviolet independent.
For a unitary skew congruence of the complete matrix
\(C(D_j^{\rm cov}+mI-2I)\), all its \(n\) pair coefficients have modulus
at most \(M+2\). Thus the C10 exterior norm of its quadratic exponential
is at most \(\exp[4n(M+2)]\) at row radius two.
This uses all pairs and the rotation-invariant exterior decomposition
norm; no invariance of the stronger canonical entry norm is asserted.

There are \(6V\) plaquettes, each contributing at most eight to \(S_W\).
The actual positive scalar reference therefore has
\[
Z_{\rm gauge}\ge
e^{-48(c+M_{\rm gauge}^2+1)V/g^2}.
\]
Combining this with (1), (7), (9), (10), the complete normalized C10
density has the explicit bound
\[
\boxed{\quad
\|\rho_j/Z_{\rm phys}\|_{2,\eta}
\le
\frac{2^{n+1}}z\,B_2
\exp\!\left[
4n(M+2)+v_2
+\frac{48(c+M_{\rm gauge}^2+1)V}{g^2}
+\frac{32V}{g_{\rm last}^2}\right].
\quad}                                                       \tag{11}
\]
All scalar degrees and all original tags remain in this estimate.
At fixed terminal physical spacing, volume and positive terminal kernel
widths, (11) is independent of the ultraviolet cutoff. It is explicitly
extensive in the terminal volume. No volume-uniform local-source claim
follows from it.

## 4. One actual all-degree source dictionary that is already explicit

At depth \(j\), put \(b=3^j\) and let the physical terminal spacing be
\(R=ab\), where \(a\) is the original spacing. The actual repeated
forest coisometry is \(Q_j\); it is not replaced by a direct path.
The forward complete block mean and contact covariance are
\[
b^{-1/2}Q_j\lambda,\qquad
c_bC^{-1},\qquad c_b=(1-b^{-1})/2 .
\]
For left-placed original odd sources the physically rescaled mean is
\(R^{-3/2}b^{-1/2}Q_j\lambda\). After the final terminal Berezin
integration, exact Gaussian composition represents its full source
functional using
\[
P_j(\chi;\eta)=
\exp\!\left[\frac{c_b}{2R^3}\eta^TC^{-1}\eta\right]
\exp\!\left[\eta^TR^{-3/2}\chi\right].                          \tag{12}
\]
The first factor has the displayed positive sign: it cancels the
negative left-source Gaussian contact generated by the forward block.
Every finite degree of the integrated functional, including coincident
contacts, is exact under the original gauge histories and any interacting
density. Equation (12) is not a pointwise formula for the sourceful
conditional density. This distinction follows from equations (10)--(12)
of the unchanged
[exact reference transport](../../stage35_followup_20261124/kernel_normalization/exact_reference_transport.md).

For external weights \(\rho_A\), the full canonical coefficient bound is
\[
\|P_j\|_{h,\rho}\le
\exp\!\left[
hR^{-3/2}\sum_A\rho_A
+\frac{c_b}{2R^3}
      \sum_{A,B}|(C^{-1})_{AB}|\rho_A\rho_B
\right].                                                     \tag{13}
\]
The labels in (13) run over every terminal position, spinor and color.
The bound is uniform in \(j\), since \(0\le c_b\le1/2\).
It also holds at radius two after replacing \(h\) by two, for that
terminal representative of the final functional. All polynomials
generated by these sources follow by exact coefficient differentiation,
with their original physical factors.

For the actual pointwise density, write \(\mathcal D_j\) for its density
relative to \(dU\,d_C\chi\). Completing the forward block Gaussian
before any other integration proves instead
\[
\begin{split}
\mathcal D_j(U,\chi;\eta)
={}&\exp\!\left[
 R^{-3/2}\eta^T\chi-\frac{c_b}{2R^3}\eta^TC^{-1}\eta\right]\\
&\quad\times
\mathcal D_j\!\left(U,\chi-c_bR^{-3/2}C^{-1}\eta;0\right).
\end{split}                                                   \tag{14}
\]
The identity holds for each complete gauge history; the translation
therefore commutes with their integration. Its final Berezin translation
recovers the positive contact in (12).

The actual C10 reference is
\(\mathcal D_j=\pi_j2^{-n}e^{-\chi^TC\chi}\rho_j\).
The two quadratic contact terms must therefore be combined before
claiming a C10 bound. Since \(1-2c_b=b^{-1}\), the exact result is
\[
\boxed{\begin{split}
\rho_j(U,\chi;\eta)
={}&\exp\!\left[
 \frac{R^{-3/2}}b\eta^T\chi
 -\frac{c_b}{2bR^3}\eta^TC^{-1}\eta\right]\\
&\quad\times
\rho_j\!\left(U,\chi-c_bR^{-3/2}C^{-1}\eta;0\right).
\end{split}}                                                   \tag{15}
\]
All higher fermion coefficients in the translated density remain.
No contact noise has been treated as physical saturation that may be
removed.

Unitarity of \(C\) and weighted Cauchy--Schwarz show that this translation
changes the exterior row radius \(h\) by at most
\(c_bR^{-3/2}(\sum_A\rho_A^2)^{1/2}\). Consequently the genuine
complete C10 source-density estimate is
\[
\begin{split}
\|\rho_j(\cdot;\eta)/Z_{\rm phys}\|_{h,\rho}
\le{}&
\exp\!\left[
\frac{hR^{-3/2}}b\sum_A\rho_A
 +\frac{c_b}{2bR^3}
       \sum_{A,B}|(C^{-1})_{AB}|\rho_A\rho_B\right]\\
&\times
\|\rho_j(\cdot;0)/Z_{\rm phys}\|_{
 h+c_bR^{-3/2}(\sum_A\rho_A^2)^{1/2}} .
\end{split}                                                   \tag{16}
\]
At \(h=2\), it suffices to know the unmarked terminal density at the
fixed enlarged radius
\[
H=2+\frac1{2R^{3/2}}\left(\sum_A\rho_A^2\right)^{1/2}.           \tag{17}
\]
The same proof as (11) supplies its bound, with
\(4n(M+2)\) replaced by \(nH^2(M+2)\) and the corresponding complete
interaction norm at \(H\). This radius is independent of the ultraviolet
depth. An available common fermion radius \(H_*>2\) admits the explicit
positive source domain
\(\sum_A\rho_A^2\le4R^3(H_*-2)^2\).

Equations (12)--(17) verify one important complete terminal source family,
at both the final-functional and the actual C10-density levels.
It is not substituted for every original local composite or source.
For a prescribed additional original insertion, the exact transport
identity must first produce its \(P_j\), with its genuine gauge dependence,
all induced higher terms and every contact. The required quantitative
condition is (4) and (10) for that full transported polynomial, at the
unchanged physical source radii. Bounds only on its linear retained row
do not imply either condition.

## 5. Remaining constructive input

For the actual C14/C15 closure, the other lanes must prove all of:

1. The exact interacting terminal matrix mass belongs to (5) of the
   reference-normalizer theorem.
2. The complete source-free remainder, including its scalar compensation,
   satisfies (7); a sufficient rooted input is
   \(\epsilon\le V^{-1}\log[1+(2A_{\rm terminal})^{-1}]\).
3. The entire original physical source/composite dictionary satisfies
   (4), (10) uniformly in the ultraviolet cutoff, with its prescribed
   physical rescalings and renormalizations.
4. The last reference gauge width in the actual C10 conversion stays
   positive at the chosen physical terminal resolution.

These are concrete finite-terminal inequalities. They do not assert
their own induction or an interacting mass trajectory. The source bounds
are useful jointly with a proof of those inequalities; the conditional
interface itself earns no C14 or C15 credit.
