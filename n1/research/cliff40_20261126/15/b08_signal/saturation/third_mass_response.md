# The third complete Gaussian mass response and the saturation interface

26 November 2026, America/Los_Angeles. Human operator: Li Botao
(`lbotao399-stack`). Author: ChatGPT, GPT-6 Astra Pro,
`/root/b08_connected_saturation`. Task: Issue149 / `cliff40-15`,
continuing original Wilson B08 in PR166. Main inspected:
`96ed5dd0ef900f1f511f68ef41460427bc97c39f`; scientific input:
`13bd685f11823b3534cf227c9ef3a64328178e82`.

## 1. Exact claim and inherited notation

Keep the complete identity-reference retained Gaussian and its
normalized map `mathcal G_m` from
[the relative-response theorem](sources/relative_gaussian_ward_response.md),
equations (1)--(7). In this note `N` is the **fine** period,
`3|N`, `N>=6`; the retained period is `N/3`. This agrees with that
relative-response source. The thermal-Gram source instead labels
the retained period by `N`; every use of its shell bound below
explicitly substitutes `N/3`.

The signed real mass cap is `|m|<=1/2592`. All four spinor and
three color coordinates, all thermal momenta, and all eighty-one
forest aliases remain. The coefficient norm is the unchanged
complete retained/source norm, with retained radius two and the
existing original source radii `rho`. The insertion polynomial is
held fixed when the Gaussian map is differentiated.

The new upper bound is

\[
 \boxed{\displaystyle
 \|\partial_m^3\mathcal G_m\|_{2,\rho\to\rho}
 \le20\sum_{k=1}^{\lceil N/6\rceil}\frac1k+60,
 \qquad |m|\le\frac1{2592}.}
 \tag{1}
\]

It remains valid for the simultaneous normalized Gaussian map
on any finite number of independent complete replicas. At zero
mass the same operator norm has the lower bound

\[
 \boxed{\displaystyle
 \left\|\left.\partial_m^3\mathcal G_m\right|_{m=0}
                  \right\|_{2,\rho\to\rho}
 \ge
 \frac{\lfloor\log_2(N/128)\rfloor+1}{16\pi^4}
                         -\frac{135}{32},
 \quad 3|N,\quad N\ge128.}
 \tag{2}
\]

The right side may be negative at moderate periods; (2) asserts
the displayed lower bound, not a positive lower bound at those
periods. It tends to infinity with `N`. Thus the previously
proved bounds `9/8` and `201/32` for the first two complete mass
responses cannot be extended to a period-independent third
response. This is a quantified real-jet statement beyond the
already known approaching complex-mass poles. It is not a claim
that the original physical Ward-mass ratio has this divergence.

## 2. Complete fourth-power thermal sum

Use the centered thermal coordinates of the
[thermal-Gram theorem](sources/thermal_gram_bounds.md), equations
(3)--(6), now on a generic period. At maximum coordinate modulus
`k-1/2` and `k` the exact counts are respectively

\[
 2(2k-1)^3,\qquad 48k^3+4k.
\]

Dividing by the fourth powers of those maximum moduli gives

\[
 \frac{2(2k-1)^3}{(k-1/2)^4}
       +\frac{48k^3+4k}{k^4}
 =\frac{32}{2k-1}+\frac{48}{k}+\frac4{k^3}
 \le\frac{84}{k}.
 \tag{3}
\]

The existing inequality `widehat p^2>=16|nu|^2/N^2` then yields
the complete normalized thermal sum

\[
 \frac1{N^4}\sum_p\frac1{(\widehat p^2)^2}
 \le\frac{21}{64}\sum_{k=1}^{\lceil N/2\rceil}\frac1k.
 \tag{4}
\]

For odd period the last full pair of shells overcounts its
last half-integer shell, which is permitted because every
summand is positive. At period one the actual value is `1/16`,
also bounded by (4). No thermal mode is removed.

Return to fine period `N` and retained period `N/3`. The exact
reference identity and its third derivative are

\[
 D_{\rm ref}^{-1}
 =\frac13\left(I+QD_W(1,m)^{-1}Q^\dagger\right),
 \qquad
 \partial_m^3D_{\rm ref}^{-1}
 =-2QD_W(1,m)^{-4}Q^\dagger.
 \tag{5}
\]

The original Fourier form factor is the inherited

\[
 f(p)=\frac1{81}\prod_{\mu=0}^3(1+2\cos p_\mu)^2.
\]

Its complete alias sum is `sum_(3p=k) f(p)=81`; hence all
alias weights `f(p)/81` sum to one. Applying the pinned
Gram construction at inverse power four, followed by (4)
at retained period `N/3`, proves

\[
 \operatorname{Gram}
   (\partial_m^3D_{\rm ref}^{-1}C_c^{-1})
 \le
 \frac{1701}{32}\left(\frac{2592}{2591}\right)^2
                  \sum_{k=1}^{\lceil N/6\rceil}\frac1k.
 \tag{6}
\]

Indeed the factor is
`2*3^4*(21/64)=1701/32`. The signed-mass factor is precisely
the fourth-power version of the original Wilson-symbol bound.
The full charge matrix preserves the isotropic row Gram
representation, as proved in the source. No operator-norm
bound on an interacting inverse is being substituted.

## 3. Complete Pfaffian chain rule at third order

The Gaussian moment of any retained monomial is its covariance
Pfaffian. The third derivative has exactly three kinds of terms:
one third covariance derivative; three times one first and one
second covariance derivative; and three first covariance
derivatives. This is the ordinary third chain rule for the
full finite Pfaffian polynomial, including every retained degree.

The old Gram constants are at most `4/3`, `3`, and `10` for
the covariance and its first two derivatives. The available
Gram reserve at retained radius two is `4-4/3=8/3`.

For the single third-derivative term, allocate the entire reserve
to that covariance direction. The same affine-coefficient
argument as the pinned response proof costs `3/8` times (6).

For the mixed first/second term use two independent auxiliary
polynomial markers with radii `4/9` and `2/15`. Their Gram
contributions are `3*(4/9)=4/3` and `10*(2/15)=4/3`.
The full mixed coefficient therefore costs

\[
 3\left(\frac49\frac2{15}\right)^{-1}=\frac{405}{8}.
 \tag{7}
\]

For the three first derivatives the marker radius is the
original `8/9`. The derivative factorial is retained:

\[
 3!\left(\frac98\right)^3=\frac{2187}{256}.
 \tag{8}
\]

Combining (6)--(8) gives the slightly sharper upper estimate

\[
 \|\partial_m^3\mathcal G_m\|
 \le
 \frac{5103}{256}\left(\frac{2592}{2591}\right)^2
           \sum_{k=1}^{\lceil N/6\rceil}\frac1k
                +\frac{15147}{256}.
 \tag{9}
\]

The strict rational inequalities

\[
 5103\,2592^2<5120\,2591^2,
 \qquad 15147<15360
\]

prove (1). These auxiliary markers are polynomial coefficient
devices, not an assertion of a uniform complex physical-mass
disk. The orthogonal direct-sum Gram construction for replicas
leaves every row constant unchanged, so (1) has no replica-count
factor. All original source and bare-coupling coefficient marks
pass through the same linear norm estimate.

## 4. A full local insertion proves logarithmic necessity

Use the full local retained bilinear

\[
                     \frac12\chi_x^TC\chi_x.
\]

It contains all four spinor and three color coordinates at the
site. It is a fixed test insertion in the admitted retained
algebra; it is not substituted for the actual bare-mass derivative
of the coarse quadratic action, which contains `partial_m D_ref`.
No field component is removed from the Gaussian integral.
The original Gaussian orientation gives

\[
 \mathcal G_m\left(\frac12\chi_x^TC\chi_x\right)
                 =-\frac12\operatorname{tr}D_{\rm ref}^{-1}(x,x).
 \tag{10}
\]

For the full unitary four-spinor charge matrix, the complete
entrywise sum is at most eight by the Frobenius inequality.
With three colors and retained radius two, its coefficient norm
is therefore at most

\[
                         \frac{2^2}{2}\,3\,8=48.
 \tag{11}
\]

This price uses only the pinned unitary charge convention. It
does not change to a field basis optimized for this insertion.

At zero mass, the Clifford identity gives the exact full-spinor
trace

\[
\begin{aligned}
 \operatorname{tr}_{\rm spin}D_W(1,0;p)^{-4}
 ={}&\frac4{\left[\sum_\mu\sin^2p_\mu+
                   (\sum_\mu(1-\cos p_\mu))^2\right]^2}\\
 &-\frac{32(\sum_\mu(1-\cos p_\mu))^2
                          \sum_\mu\sin^2p_\mu}
 {\left[\sum_\mu\sin^2p_\mu+
                   (\sum_\mu(1-\cos p_\mu))^2\right]^4}.
\end{aligned}
 \tag{12}
\]

The scalar squared modulus of this full normal Wilson symbol is

\[
\begin{aligned}
 \sum_\mu\sin^2p_\mu+
       \left(\sum_\mu(1-\cos p_\mu)\right)^2
 ={}&2\sum_\mu(1-\cos p_\mu)\\
 &+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\ge
                 2\sum_\mu(1-\cos p_\mu).
\end{aligned}
 \tag{13}
\]

Consequently (12) has the global lower bound

\[
 \operatorname{tr}_{\rm spin}D_W(1,0;p)^{-4}
 \ge4\|D_W(1,0;p)^{-1}\|^4
                     -8\|D_W(1,0;p)^{-1}\|^2.
 \tag{14}
\]

The negative term is controlled on the **entire** momentum set
by the already proved alias and second-power thermal bound:

\[
 \frac1{N^4}\sum_p f(p)\|D_W(1,0;p)^{-1}\|^2
                         \le9\frac{15}{16}=rac{135}{16}.
 \tag{15}
\]

For the positive term, consider every integer
`0<=k<=floor(log_2(N/128))`. Include all sixteen independent
sign choices of the coordinate boxes

\[
 \nu_0=\pm(j_0+\tfrac12),\qquad
 \nu_i=\pm j_i\ (i=1,2,3),\qquad
                  2^k\le j_\mu<2^{k+1}.
 \tag{16}
\]

They are disjoint subsets of the actual thermal grid, and each
level contains exactly `16*2^(4k)` momenta. Their norms obey

\[
 |p|\le\frac{2^{k+3}\pi}{N}<\frac14,
 \tag{17}
\]

where the last inequality follows from `2^k<=N/128` and `pi<4`.
For every momentum with `|p|<=1/4`, the original form factor and
symbol satisfy

\[
\begin{aligned}
 f(p)
 &\ge81\prod_\mu(1-p_\mu^2/3)^2
 \ge81(1-2|p|^2/3)
 \ge\frac{621}{8}>72,\\
 \|D_W(1,0;p)^{-1}\|^4
 &\ge\frac{(64/65)^2}{|p|^4}
 \ge\frac8{9|p|^4}.
\end{aligned}
 \tag{18}
\]

The first line uses `cos u>=1-u^2/2` and the elementary product
inequality for factors between zero and one. The second uses
`sum sin^2 p<=|p|^2`, `sum(1-cos p)<=|p|^2/2` and
`|p|^2<=1/16`. Thus `f(p)||D_W^{-1}||^4>=64/|p|^4`.
Every complete signed box level (16) contributes at least

\[
 \frac{16\,2^{4k}}{N^4}
       \frac{64N^4}{2^{4k+12}\pi^4}
                         =\frac1{4\pi^4}.
 \tag{19}
\]

Keeping all other modes in (14)--(15), rather than deleting
them, therefore yields

\[
\begin{aligned}
 &\left.\partial_m^3\mathcal G_m
                \left(\frac12\chi_x^TC\chi_x\right)\right|_{m=0}\\
 &=\frac3{N^4}\sum_p f(p)
                      \operatorname{tr}_{\rm spin}D_W(1,0;p)^{-4}\\
 &\ge
 \frac{3[\lfloor\log_2(N/128)\rfloor+1]}{\pi^4}
                            -\frac{405}{2}.
\end{aligned}
 \tag{20}
\]

The factor three in the exact middle line includes all adjoint
colors and the `1/3` forest-block scalar. Dividing (20) by the
unchanged complete coefficient price (11) proves (2).
Multiplication by a product of existing source labels gives the
same operator-norm test in a nonempty source coefficient, with
its original radius factors on both sides. No new source family
or restricted field integration is required.

## 5. Why parity does not remove the physical long line

In a complete Wick graph, sum the fine-fermion degrees at every
vertex in any specified set. The result is twice its internal
edge count plus the number of covariance lines crossing its
boundary. Consequently the parity of that boundary count equals
the parity of the total inserted fermion degree in the set.

The action vertices are even. Each original current and the full
`B_0` is odd, including its cubic part. A cut containing exactly
one original odd current insertion therefore has an odd number
of crossing covariance lines. One crossing line is permitted.
A source-free connected cut instead has an even number and at
least two. The vacuum statement cannot be used for the cuts
separating the physical source pair.

Repeated complete quadratic mass insertions along that permitted
line give the exact matrix derivatives

\[
 \partial_m^jD_W(1,m)^{-1}
                  =(-1)^j j!D_W(1,m)^{-j-1}.
 \tag{21}
\]

This is a complete matrix identity, not a selected-mode ansatz.
The new calculation (12)--(20) measures the first nonuniform
complete Gaussian response caused by these powers in four
dimensions. Vacuum-cluster cancellation alone cannot turn all
source cuts into two-line cuts.

## 6. Consequence for the proposed B08 continuation

The preceding physical-saturation theorem uses the global
estimate `||R||<=b V_c/2`, then requires `b V_c/2<log2` to
invert its complete source-empty parameter series. That is a
sufficient finite-volume argument. This note neither claims
that its volume condition is necessary nor replaces it by a
new physical-partition lower-bound prerequisite.

Exact real quadratic mass changes can be resummed in the
reference: the already proved maps `mathcal G_m` and their first
two real derivatives are uniformly bounded throughout the signed
cap. This is a prior input, not a new interacting estimate here.
What cannot be propagated unchanged through physical saturation
is a volume-independent bound on every mass derivative, or a
complete fixed-radius mass coefficient norm with a common
volume-independent bound. Equation (2) already contradicts that
stronger proposed operator statement at the full identity reference.

For B08 the original mass slope needs the appropriate first real
derivative, and a controlled comparison can use the already
available second real jet. Neither is ruled out by this result.
Any use of a third jet now has the explicit price (1), which is
also valid with arbitrary finite replicas and complete original
source marks. The actual source-anchored interacting comparison,
its compensating mass coefficient, the coarse complement and
the two independent coarse integrations are still unsupplied.

The result does not infer a third-derivative divergence of the
physical Ward ratio: its particular source readouts may cancel
terms, and its common physical partition cancels exactly. It
also does not construct an interacting counterexample or add
full C15 as a prerequisite. B08 remains open; accepted Wilson
score40 is unchanged.

## 7. Verification

Run `python3 -I -B verify_third_mass_response.py --check`.
The verifier checks the exact imported source identities, full
Clifford trace and charge-orientation identities, complete thermal
shell counts, all dyadic sign choices in finite geometry fixtures,
the exact affine-Pfaffian chain-rule prices, and complete local
twelve-component Gaussian source polynomials computed from all
fine thermal modes on finite reference lattices. The auxiliary
graph checks retain the odd-source cut parity and the complete
mass-insertion chain identity. The all-period inequalities are
the analytic argument above, not a claim inferred from a finite
lattice sample. A separate internal AI review is required.
