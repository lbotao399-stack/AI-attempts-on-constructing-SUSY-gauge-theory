# Coefficientwise centered action along the guarded compact contour

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This note proves a local coefficientwise energy comparison for the
absolute guarded contour. It centers every physical atom at the actual
complex stationary field. The global mean action is kept explicitly,
and the linear subtractions cancel by its exact stationary equation.
There is no good-exterior-volume constant.

The fine-variable incidence bound supplies a complete Gaussian row
comparison. Section 5 also retains roots in distant stationary-background
atoms by the separately proved marked composition lemma. The local
incidence count is not a substitute for that rooted estimate.

## 1. Local coordinates, analytic input and one safe atom budget

Use the absolute contour and local integration coordinates of
[compact_cycle_homotopy.md](compact_cycle_homotopy.md):
\[
 U_e=E_e e^{iv_e\cdot\sigma/2},\qquad
 F_{z,e}(U)=e^{\chi_e(U)A_e(z)}U_e,\qquad
 A_e(z)=\log[U_{*,e}(z)E_e^{-1}].
 \tag{1}
\]
The full constant \(A_e(0)\) is retained. It is made small by the
simultaneous real curvature and coarse-radius restriction, not
by shrinking only nonconstant coefficients.

For definiteness choose
\[
                    r_1=10^{-6},\qquad \tau=r_1^2=10^{-12}.
 \tag{2}
\]
Take an input coarse radius \(\rho_0>0\) at which the complete
connected composition theorem gives the anchored coefficient bounds
\[
 \sup_e\|A_e\|_{\rho_0,\beta}\le1/400,\qquad
 \rho_0\le1/400,\qquad
 \sup_e\|E_e^{-1}U_{*,e}(z)-1\|_{\rho_0,\beta}\le1/1000.
 \tag{3}
\]
These are genuine coefficient envelope conditions, not only pointwise
bounds. Require also the full connected support reserve
\[
                     \beta\le\frac{\log2}{194481}.
 \tag{4}
\]
The number \(194481=81\cdot7^4\) contains one complete radius-three
cell guard with all its fine sites. The actual constant/background
stationary atoms belong to (3).

For the independent substitution margin used in Section 5, put
\[
                         r_{\rm sub}=r_1/16 .
 \tag{4a}
\]
Shrink the positive real curvature domain and input coarse radius
simultaneously so that each full stationary-displacement map, its
full stationary logarithm, and each frozen-base copy used in a
formula has anchored three-generator coefficient norm at most
\(r_{\rm sub}\); also take \(\rho_0\le r_{\rm sub}\).
The explicit simultaneous reduction (14b)–(14c) of the extraction
composition theorem supplies this nonempty domain. Each map slot
is temporarily allowed the independent component radius
\(2r_{\rm sub}\) below. This is a separate reserve from the fine
Taylor radius \(r_1\).

Let \(s_\ell(z,U)\) be one physical Wilson plaquette term or one
dimensionless full normalized-kernel term, using its actual retained
constant. The complete coefficientwise compact envelopes of
\[
          s_\ell(z,F_z(U))
 \tag{5}
\]
have anchored sum at most 128 at radius \(\rho_0\), after the
finite guard is adjoined to their connected background supports.
The same bound holds for
\[
 P_\ell(z,w)=s_\ell(z,U_*(z)e^{iw\cdot\sigma/2})
 \tag{6}
\]
at coarse radius \(\rho_0\) and independent fine component radius
\(r_1\), also with the independent substitution-slot margin just
specified.

Here is a direct sufficient verification of this conservative number.
A Wilson term is \(4-2\operatorname{Tr}U_p\); four complete factors
with coefficient norm at most \(e^{1/400}\) give a scalar majorant
less than 16. For a kernel whose denominator is frozen by a rough
guard, the dimensionless real logarithmic denominator difference
has absolute value at most four and has no positive coarse degree.
Its numerator coefficient norm is at most
\(4e^{3\rho_0/2+3/400}<8\), and its retained constant is four.
Thus that full kernel has majorant at most 16.

For the other kernels, the contour theorem gives
\(\|\sqrt{\det M}-1\|\le1/8\). Put \(t=4/g^2\), \(g\le1/4\).
The exact normalization formula gives
\[
\begin{split}
 g^2[\log Z(ta)-\log Z(t)]
 ={}&4(a-1)-\frac32g^2\log a\\
 &+g^2[\log(1+\varepsilon(ta))-\log(1+\varepsilon(t))].
\end{split}
\tag{7}
\]
The first norm is at most \(1/2\), the second at most
\((3/32)\log(8/7)<3/128\). Cauchy's bound from the zero-free
\(1/4\)-disk makes the last norm at most \(g^4\le1/256\).
Their sum is less than one. The complete normalized kernel is
again bounded by 16.

The full-mean functions (6) have the same near-unit bound: (3) and
\(e^{3r_1/2}-1\le3r_1\) put each of their three nonforest factors
within \(1/1000+3r_1<1/100\) of its local staircase value.
Their exact arithmetic average and denominator therefore obey
the same zero-free argument. All these estimates are obtained
from positive absolute coefficient convolutions before taking
the compact supremum.

Adjoining the finite guard costs at most two by (4). Keeping the
complete local coarse transports and their support connectors
costs at most another factor two after the same reserved
exponent is used. The bound \(128>16\cdot2\cdot2\) includes both
such losses. It leaves a factor two of slack. This verification
requires the complete small anchored norms (3), including their
declared supports; a pointwise stationary bound is insufficient.

For the independent slots of (4a), their complete exponential
majorants are bounded by those of three coordinates at
\(2r_{\rm sub}=r_1/8\). Including the independent fine-coordinate
radius \(r_1\) and local coarse radius \(\rho_0\le r_{\rm sub}\)
still puts every factor inside the \(1/100\) displacement budget
above. Thus the same 128 bound holds before substituting the
maps, at their doubled slot radius. It is not inferred only
after substitution.

## 2. Holomorphic centering of every individual atom

Define the full value and linear polynomial of (6) at \(w=0\) by
its exact Taylor coefficients. Set
\[
 \widetilde s_\ell(z,v)=
     s_\ell(z,F_z(Ee^{iv\cdot\sigma/2}))
     -P_\ell(z,0)-P_\ell^{(1)}(z;v).
 \tag{8}
\]
Here \(P_\ell^{(1)}(z;v)\) is the entire first-degree fine-coordinate
polynomial; every fine direction occurring in that physical atom
is retained. It is a notation for an exact Taylor polynomial, not
a removal of a field or source sector.

The stationary equation at the actual complex mean gives
\[
                    \sum_\ell P_\ell^{(1)}(z;v)=0
                    \quad\hbox{for every complete }v.
 \tag{9}
\]
Consequently the exact centered action is
\[
\boxed{\displaystyle
 \sum_\ell\widetilde s_\ell(z,v)
   =S(z,F_z(Ee^{iv\cdot\sigma/2}))
                         -S(z,U_*(z)).}
\tag{10}
\]
The complete mean action on the right stays as its original scalar
factor in the blocking integral. It is never bounded separately by
an exterior-volume exponential.

In a neighborhood of \(v=0\), all guard factors equal one and
the first term in (8) equals \(P_\ell(z,v)\).
Thus every \(\widetilde s_\ell\) has zero fine constant and linear
term there, separately. Globally (8) is holomorphic in the coarse
variables and only \(C^1\) in the original real integration
variables. No global fine analyticity of the cutoff is asserted.

## 3. All nonconstant coarse coefficients and the fine energy

Reduce the coarse coefficient radius from \(\rho_0\) to
\(\rho=\theta\rho_0\), where \(0<\theta\le1\). Keep only the exact
difference
\[
        \Delta\widetilde s_\ell(z,v)
               =\widetilde s_\ell(z,v)-\widetilde s_\ell(0,v).
 \tag{11}
\]
Every coefficient in this difference has positive coarse degree.
Its coefficient envelope therefore gains a factor at most
\(\theta\). This does not discard any constant background
stationary factor occurring inside such a coefficient.

Let \(W_\ell\) be the complete radius-three cell guard used in the
real positive-cut note. If \(|v_f|\le\sqrt{\tau}/4\) for every
one of its nonforest links, then
\[
 b_f=4\sin^2(|v_f|/4)\le|v_f|^2/4\le\tau/64<\tau .
 \tag{12}
\]
All cutoff factors relevant to the atom equal one. In this case
(11) is the positive-coarse-degree part of the fine Taylor
series of (6), with its entire degrees zero and one removed.
Using the complete coefficient budget 128 at \(r_1\) and
\(\sqrt{\tau}/4=r_1/4\), it follows coefficientwise that
\[
 \|\Delta\widetilde s_\ell(z,v)\|_{\rho,\beta}
       \le\frac{128\theta}{r_1^2}
                              \sum_{f\in W_\ell}|v_f|^2.
 \tag{13}
\]
To check the coefficientwise statement, for a fine monomial of
degree \(n\ge2\), reserve two of its factors for
\(\sum_f|v_f|^2\) and bound the other factors by \(r_1^{n-2}\).
The sum over all fine and coarse monomials is exactly controlled
by the input absolute coefficient norm.

Otherwise some guard variable has
\(|v_f|>\sqrt{\tau}/4\). The three terms of (8) have nonconstant
coarse coefficient envelopes bounded respectively by
\(128\theta\), \(128\theta\), and
\(128\theta(2\pi)/r_1\). The last estimate follows from
the full first-degree coefficient sum of (6), bounded by
\(128/r_1\); each principal coordinate has absolute value at most
\(2\pi<8\). Therefore
\[
 \|\Delta\widetilde s_\ell(z,v)\|_{\rho,\beta}
       \le\theta(256+1024/r_1)
       \le\frac{16\theta}{\tau}(256+1024/r_1)
                              \sum_{f\in W_\ell}|v_f|^2 .
 \tag{14}
\]
This estimate applies to truly rough configurations as well as
transition guards. Its kernel denominators are controlled by
the exact dichotomy of the contour theorem; no derivative
near a vanished arithmetic average was used.

Since \(\tau=r_1^2\), the second displayed coefficient is larger
than the one in (13). Thus a common explicit bound is
\[
\boxed{\displaystyle
 \|\Delta\widetilde s_\ell(z,v)\|_{\rho,\beta}
 \le
 \frac{16\theta}{\tau}(256+1024/r_1)
                              \sum_{f\in W_\ell}|v_f|^2 .}
\tag{15}
\]

The bounds (13)–(15) can be implemented as individual
coefficient-specific scalar envelopes before their sum.
Use the positive monomial majorants of (5)–(6), and apply the
same near/far division, which depends only on the original
real fine coordinates. A real-part estimate at one complex
coarse point is not being substituted for this operation.

## 4. The actual fine-variable incidence and an explicit margin

The 486 plaquette atoms and four kernel atoms per cell, with their
radius-three guards, give the complete incidence count
\[
                490\cdot7^4=1176490.
 \tag{16}
\]
Summing (15) therefore gives the global coefficientwise energy row
comparison
\[
\boxed{\displaystyle
 \sum_\ell\|\Delta\widetilde s_\ell(z,v)\|_{\rho,\beta}
 \le
 \frac{18823840\,\theta}{\tau}(256+1024/r_1)
                              \sum_e|v_e|^2 .}
\tag{17}
\]
The multiplication is \(16\cdot1176490=18823840\).
There is no summand independent of \(v\) and no factor of the
good exterior volume.

For example, with the unguarded curved on-site Hessian
\(h=1/6816\), the explicit radius restriction
\[
 \theta\le
 \frac{h\tau}{
 64\pi^2\cdot18823840(256+1024/r_1)}
 \tag{18}
\]
makes the coefficient in (17) at most \(h/(64\pi^2)\).
This leaves a definite part of the guarded real on-site
confinement for the complex activity comparison. The absolute
real displacement has its separate bound in
[guarded_real_positive_cuts.md](guarded_real_positive_cuts.md);
(18) controls only its nonconstant coarse variation.

At \(v=0\) the cutoff is constant, so the true analytic vacuum
Hessian is the complete physical stationary Hessian.
Its nonconstant coarse coefficients can be bounded separately
by extracting the second fine Taylor degree from (6).
Those coefficients, with their actual endpoints and complete
coarse supports, are the precision perturbation required by
the complex Gaussian theorem.

## 5. The full rooted functional energy envelope

Equations (15) and (17) control coefficient sums anchored to a
physical atom and the complete fine-variable energy rows.
The bound (16) cannot count a root that lies far away in a
stationary-mean background support. Use the separate rooted
norm in Section 6 of
[coarse_composition_and_guard_support.md](../extraction/coarse_composition_and_guard_support.md).

Concretely, every factor of a physical word or of its analytic
normalized-kernel series has its full connected mean/coarse
coefficient atom. A root either lies in the finite \(W_\ell\),
or in one of these attached atoms. In the latter case the
product rule marks that factor and uses its rooted bound;
the other factors use the anchored bound. The same marked
series is used for the mean value, first derivative,
Hessian, and the whole coarse difference (11). The cutoff
guard itself is local in the original coordinates and does
not require analytic composition through a nonlocal \(C^1\)
function.

Let \(R_A,R_u\) be those full rooted three-generator norms,
including the stationary constants, at the input radius and
support exponent. A sufficient complete map budget is
\(R_{\rm maps}=2(R_A+R_u)\), counting frozen copies as well.
The independent doubled slot bound verified after (4a)
permits marking an input leg with cost \(128/r_{\rm sub}\).
For a monomial with \(n\) map legs the unused ratio supplies
\(n2^{-(n-1)}\le1\), which pays all choices of the marked leg.
The complete rooted coefficient energy envelope is therefore
\[
\boxed{\displaystyle
 \theta\,1176490\,e^{194481\beta}
 \left[\frac{128}{r_1^2}
       +\frac{16(256+1024/r_1)}{\tau}\right]
 \left(1+\frac{2(R_A+R_u)}{r_{\rm sub}}\right).}
 \tag{19}
\]
This is the energy lemma of the extraction note with its
scalar budget multiplied by four. The first root placement
is in the finite guard; the second is in any complete
stationary/background atom. Every scalar Taylor coefficient
has its own envelope before the sums are taken.

The fine-variable energy row estimate (17) and full rooted
coefficient estimate (19) serve different purposes and are
both retained. A further fixed positive reduction of
\(\theta\) can meet any specified positive target in either.

A complete rough-activity application must now insert these
envelopes, the enlarged finite collars and positive gap of
the guarded real note, the Haar trace-log, and the complex
Gaussian comparison. Passing from an exponential energy
envelope to individual activity-coefficient envelopes still
requires its explicit positive quadratic reserve. This note
does not infer that final matching or interacting-scale
induction from the action comparison alone.
