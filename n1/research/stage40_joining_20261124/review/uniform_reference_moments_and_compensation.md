# Uniform full-reference moments and the exact compensation budget

**24 November 2026. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, scope-review agent.**

Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27),
Wilson–Majorana, unchanged C12/C13. Input commit:
3a1ef24ce9aa14136449c3935b159c9be1332f9c.
Output scope: this packet's review directory.

This is an authored bounded result, requiring a separate mathematical
review. It proves simultaneous moments for the specified positive gauge
and corrected fermion reference at every repeated free depth, followed
by a complete strong-source absorption estimate. The exact scalar
compensation of the physical density is an additional stated condition.
No actual later interacting output is asserted to satisfy that condition.

The inputs are:

- [The positive compact gauge reference](../../stage40_20261124/reference/positive_compact_reference.md),
  especially its equations (8), (10), (15), and (21).
- [The full compact fermion reference](../../stage40_locality_20261124/review/all_compact_curvature_gap.md),
  including its full scalar penalty, oriented Pfaffian, and complete
  inverse and logarithm atoms.
- [The complete strong-source bound](../../stage40_locality_20261124/compensator/complete_strong_source_bound.md).
- [The actual relative plaquette comparison](../../stage40_followup_20261124/integration/curved_relative_stability.md),
  equations (6)–(13).
- [The common-family marginal theorem and periodic-volume argument](../../stage40_followup_20261124/integration/curved_compact_marginals.md),
  section 1.

All 244 nonforest links and all eighty normalized orbit Haar variables
per cell remain. The full spinor-color matrices, winding multiplicities,
and original source convention are unchanged.

## 1. Full compact coordinates and constants fixed before the coupling

Use the exact staircase reference E of the input proof and its principal
coordinates

\[
 U_e=E_e\exp(iu_e\cdot\sigma/2),\qquad |u_e|\le2\pi,
 \qquad u_e=g\phi_e.
 \tag{1}
\]

The norm on a complete cell vector has 732 real gauge coordinates.
The orbit Haar variables are spectators in the gauge-invariant reference
energy; they are still integrated in source-dependent quantities.
Let the fundamental coarse plaquette chord be bounded by delta, with

\[
                         0\le\delta\le g^2\le1.
 \tag{2}
\]

The fine staircase plaquette is identity or a complete coarse plaquette,
so the same chord bound holds at every fine plaquette. No holonomy is
assumed small.

Retain alpha, M_K, and sigma_+ from the positive gauge-reference proof.
Write kappa for its existing coefficient alpha/722. The lattice sums
used below are

\[
 \begin{split}
 S_0(q)&=\left(\frac{1+q}{1-q}\right)^4,\\
 S_1(q)&=\frac{8q(1+q)^3}{(1-q)^5},\\
 S_2(q)&=\frac{8q(1+q)^2(1+8q+q^2)}{(1-q)^6}.
 \end{split}                                                    \tag{3}
\]

They are the exact sums of 1, the displacement length, and its square,
respectively, against q to that length on the integer four-dimensional
lattice. In formulas containing S_0, S_1, and S_2 at the gauge exponent
below, their argument is written explicitly.

Define the following three numerical bounds, all independent of depth
and volume:

\[
 \begin{split}
 c_g={}&\frac{\alpha}{1230288\pi^2},\\
 F_+={}&12+
 12(M_K+\kappa)S_0(e^{-\sigma_+})
       [S_0(e^{-\sigma_+})+2S_1(e^{-\sigma_+})],\\
 C_+={}&\frac{217}{18}+
 24(M_K+\kappa)S_0(e^{-\sigma_+})
       [S_0(e^{-\sigma_+})+S_2(e^{-\sigma_+})].
 \end{split}                                                    \tag{4}
\]

The fermion constants M_f, sigma, R, and the complete curvature penalty
are exactly those of the compact fermion-reference proof. The uniform
bare mass interval in that proof is retained:

\[
                         |m|\le\frac1{4M_f}.
 \tag{5}
\]

## 2. Global relative stability of the positive gauge reference

The positive-reference identity is

\[
 \begin{split}
 S_j^+(U)={}&\kappa S_W(U)\\
 &+\frac14\sum_{x,\mu<\nu}\operatorname{Tr}\!\left(
  \left[\sum_z
   \bigl(\sqrt{K_{j,\mu\nu}-\kappa}\bigr)(z)
   P_{x,z}f_{x+z,\mu\nu}P_{x,z}^{\dagger}\right]^2\right)\\
 &+2(1-\kappa)\sum_p
              \left(1-\frac12\operatorname{Tr}U_p\right)^2.
 \end{split}                                                    \tag{6}
\]

All square terms in (6) are the full matrix squares. Their connecting
paths and winding offsets remain. The coefficient bound from the source is

\[
 \left|\bigl(\sqrt{K_{j,\mu\nu}-\kappa}\bigr)(z)\right|
       \le\sqrt{M_K+\kappa}\,e^{-\sigma_+|z|_1}.
 \tag{7}
\]

For a unitary word, the exact Duhamel derivative of the exponential in
(1) gives

\[
 \|U_p-E_p\|\le\frac12\sum_{e\in p}|u_e|,
 \qquad
 \|P(U)-P(E)\|\le\frac12\sum_{e\in P}|u_e|.
 \tag{8}
\]

Occurrences are counted with multiplicity. In particular

\[
 \begin{split}
 \|f_p(E)\|&\le2\delta,\\
 \|f_p(U)-f_p(E)\|&\le\sum_{e\in p}|u_e|,\\
 \|P(U)f_p(U)P(U)^\dagger-P(E)f_p(E)P(E)^\dagger\|
 &\le\sum_{e\in p}|u_e|+2\delta\sum_{e\in P}|u_e|.
 \end{split}                                                    \tag{9}
\]

For Hermitian matrices the exact square difference is
one half the trace of the background matrix times its change, plus
one quarter the trace of the square of that change. Dropping only this
last nonnegative term gives a lower bound. Applying (7)–(9) and
summing all translations and orientations gives the lower contribution

\[
 -\delta\left[
 12(M_K+\kappa)S_0(e^{-\sigma_+})^2
 +24\delta(M_K+\kappa)S_0(e^{-\sigma_+})S_1(e^{-\sigma_+})
 \right]\sum_e|u_e|.
 \tag{10}
\]

Here a link belongs to six plaquettes. For a fixed displacement,
the sum of occurrences in translated paths is bounded by its length,
and there are six orientations. These are covering-space counts and
also bound all periodic coincidences.

For the final square in (6), the background scalar deficit is at most
delta squared divided by two. Its change is at most half the sum of
the four link lengths. Its lower contribution is therefore

\[
                   -6(1-\kappa)\delta^2\sum_e|u_e|.
 \tag{11}
\]

The actual normalized averaged-kernel energies V_g are nonnegative,
vanish at E, and are kept exactly. The relative plaquette identity and
the verified path fillings give

\[
 \begin{split}
 \kappa[S_W(U)-S_W(E)]+\sum V_g
 &\ge\frac{\kappa}{1704\pi^2}\sum_e|u_e|^2
                   -12\kappa\delta\sum_e|u_e|.
 \end{split}                                                    \tag{12}
\]

To check the first coefficient, the filling inequality controls the
squared fundamental chords with coefficient 1/1704; on the principal
domain, 2 sin(|u_e|/4) is at least |u_e|/pi. The linear term follows
directly from the full relative plaquette trace and (8). The factor
1 minus kappa multiplying the unused kernel energy is nonnegative.

Combining (10)–(12), using delta at most one, proves the promised
all-compact lower bound:

\[
 \boxed{\quad
 S_j^+(U)-S_j^+(E)+\sum V_g
       \ge c_g\sum_e|u_e|^2-F_+\delta\sum_e|u_e|.
 \quad}                                                        \tag{13}
\]

There is no subtraction of an extensive coarse action in the error.
This statement holds for a field supported on any chosen union of cells,
with every other relative link set to zero in the same full action.

For later use one also needs an upper bound. The square of the change
in the middle line of (6) is bounded by weighted Cauchy–Schwarz. Its
total coefficient of the squared link lengths is at most

\[
 24(M_K+\kappa)S_0(e^{-\sigma_+})
       [S_0(e^{-\sigma_+})+\delta^2 S_2(e^{-\sigma_+})].
 \tag{14}
\]

Indeed the plaquette part uses
(sum of four lengths) squared at most four times their square sum;
the path part uses its length times its square sum. A second translated
path count supplies the second length moment. The remaining Wilson,
quartic, and kernel contributions sum to at most 217/18.
The same cross terms as before now have the other sign. Consequently

\[
 S_j^+(U)-S_j^+(E)+\sum V_g
       \le C_+\sum_e|u_e|^2+F_+\delta\sum_e|u_e|.
 \tag{15}
\]

## 3. The full corrected Pfaffian adds a local linear cost

Let \(L_j\) be the entire corrected lifted matrix and let
\(\mathcal W_{f,j}^+\) be its positive oriented Pfaffian. The source theorem
gives its inverse operator norm at most 4 M_f everywhere on the compact
domain. In forest coordinates Q_3 is constant.

For a single link varied in a unit real Pauli direction, the adjoint
transport derivative has operator norm at most one. The sum of all
Dirac path derivatives at that link has trace norm at most
\(48S_1(e^{-\sigma})\): twelve full spinor-color rows times the
coefficient bound four times the translated path occurrence count.
The factor one half in the logarithmic Pfaffian derivative then costs
at most \(96M_fS_1(e^{-\sigma})\).

For the curvature penalty, a derivative of
6 minus twice the adjoint trace costs at most six per plaquette
occurrence. A link has six incident occurrences, and a given plaquette
belongs to at most (12R+1) to the fourth power of the penalty balls.
The complete twelve-dimensional diagonal block and the same trace
identity give the following bound:

\[
 \begin{split}
 F_f={}&96M_f S_1(e^{-\sigma})\\
 &+864M_f^2 R^2[72S_1(e^{-\sigma})+288]^2(12R+1)^4,\\
 \left|\log\mathcal W_{f,j}^+(U)
             -\log\mathcal W_{f,j}^+(E)\right|
 &\le F_f\sum_e|u_e|.
 \end{split}                                                    \tag{16}
\]

This uses the full matrix identity
the derivative of log Pf(CL_j) equals one half the trace of
L_j inverse times the derivative of L_j. No physical Pfaffian has
been inverted. All real paths in the comparison retain the corrected
gap, including at zeros of the uncompensated physical operator.

Define the full positive reference energy, only as an energy of this
specified reference measure, by

\[
 \mathcal H_j^+(u)=S_j^+(U)+\sum V_g
                              -g^2\log\mathcal W_{f,j}^+(U).
 \tag{17}
\]

For a relative field supported on whole cells Gamma, equations
(2), (13), and (16) and the 244-link Cauchy–Schwarz inequality give

\[
 \begin{split}
 \frac{\mathcal H_j^+(g\phi)-\mathcal H_j^+(0)}{g^2}
 &\ge c_g\sum_{x\in\Gamma}|\phi_x|^2
           -(F_++F_f)g\sum_{e\in\Gamma}|\phi_e|\\
 &\ge\frac{c_g}{2}\sum_{x\in\Gamma}|\phi_x|^2
          -\frac{122(F_++F_f)^2g^2}{c_g}|\Gamma|.
 \end{split}                                                    \tag{18}
\]

The factor 122 is 244 divided by two. Fix

\[
                  g^2\le\frac{c_g}{122(F_++F_f)^2}.
 \tag{19}
\]

The last error in (18) is then at most one per cell. All constants
in (19) were fixed before g and are independent of j and volume.
There is no nonlocal stationary center in this proof.

## 4. Normalized simultaneous moments of this full reference

In the unwhitened coordinates (1), the exact product Haar measure is

\[
 d\mu_x(\phi_x)=\prod_{e\ {\rm in\ cell}\ x}
  \frac1{16\pi^2}
  \left[\frac{\sin(g|\phi_e|/2)}{g|\phi_e|/2}\right]^2
  \mathbf1_{g|\phi_e|\le2\pi}\,d^3\phi_e.
 \tag{20}
\]

The omitted factor g to the power 732 per cell cancels in this
normalized reference law. Equation (20) is independent of the coarse
background. The scalar K_0 factors, the background action, and the
background Pfaffian cancel only in this explicitly normalized reference
expectation; their exact physical prefactors are not set to one.

For every positive Gaussian coefficient t, its moment is bounded by

\[
 \int e^{-t|\phi_x|^2}\,d\mu_x
 \le\left[\frac1{16\pi^2}\left(\frac{\pi}{t}\right)^{3/2}\right]^{244}.
 \tag{21}
\]

On the cube with all 732 scalar coordinates between minus one and one,
g at most one implies g times each link length is less than pi.
The measure of the cube is at least \((2/\pi^4)^{244}\).
Equations (15)–(17) give the energy upper bound
732(C_++F_++F_f) per cell on this cube. A common partition lower
bound per cell is therefore

\[
 \left(\frac2{\pi^4}\right)^{244}
                       e^{-732(C_++F_++F_f)}.
 \tag{22}
\]

Here the harmless estimate 244 times the square root of three at most
732 bounds the linear term. Equation (18) supplies the uniform
superstability coefficient c_g/2 and additive cost one.

For completeness the two-region regularity is also uniform. Take
common positive atom parameters a,s from the full compact inverse
theorem, reduced if necessary so that 2a+3s is less than sigma_+.
Let A_+ be the explicit complete scalar rooted bound in equations
(15)–(16) of the positive gauge-reference proof, with its specified
complex-radius replacement. Let A_f be the complete scalar rooted
bound in equations (35)–(40) of the compact fermion-reference proof.
These are finite explicitly displayed lattice sums and operator bounds,
independent of depth, volume, and the compact center.

For two distinct fine links, the complete coefficient norm gives a
mixed directional derivative bound

\[
 \left|\partial_e\partial_{e'}(S_j^+-g^2\log\mathcal W_{f,j}^+)\right|
 \le\frac{2(A_++A_f)}{s^2}
                  e^{-a\,\operatorname{dist}_1(e,e')}.
 \tag{23}
\]

One uses the atom's actual connected support, which must contain both
links. The Pauli directional tangent at any real exponential coordinate
has norm at most one. Since the links in (23) are distinct, there is
no same-link second derivative of that coordinate change. This avoids
assuming invariance of the absolute coefficient norm under nonlinear
coordinate changes.

For links in cells at maximum-coordinate distance r, their basepoint
distance is at least 3r minus eight. Summing their two complete
244-link vectors costs at most 244 times the product of their cell
lengths. Twice integrating the mixed derivative and using twice that
product at most the sum of squares gives the regularity kernel

\[
 \Psi(r)=
 \left[
 64e^{3a}+\frac{488e^{8a}(A_++A_f)}{s^2}
 \right]e^{-3ar}.
 \tag{24}
\]

The first term pays the actual normalized block potential. Its support
meets two neighboring coarse cells, there are at most eight incident
supports, and its nonnegative zero-centered value is at most the sum
of squared link coordinates in that support divided by eighteen.
The three evaluations in a two-region difference obey this elementary
bound even at a canceled path average. No global Hessian of its
logarithmic normalizer is assumed.

In particular, for disjoint cell sets, the interaction difference of
the scaled energy in (18) is at most

\[
 \frac12\sum_{x\in J}\sum_{y\in K}
       \Psi(\operatorname{dist}_\infty(x,y))
                         (|\phi_x|^2+|\phi_y|^2).
 \tag{25}
\]

The exponential kernel in (24) is summable in four dimensions, uniformly
on periodic tori. Equations (18), (21), (22), and (25) verify every
common-family hypothesis of the cited marginal theorem. The additive
one-per-cell lower-bound term is permitted by Ruelle's superstability
assumption. The periodic terminal-volume normalization is handled by
the cited section 1 argument with these new common constants.

Consequently there is one finite constant delta_R,+ such that all
cell marginals of this normalized positive reference obey

\[
 \rho_K^+(\phi_K)
 \le\exp\left[\delta_{R,+}|K|
                       -\frac{c_g}{4}\sum_{x\in K}|\phi_x|^2\right].
 \tag{26}
\]

As in the imported theorem, this is an existence constant for the
displayed common inputs; no numerical evaluation of it is claimed.
Set the moment coefficient t_0=c_g/8 and define

\[
 B_+=\max\left\{1,\,
 e^{\delta_{R,+}}
 \left[\frac1{16\pi^2}
                  \left(\frac{\pi}{t_0}\right)^{3/2}\right]^{244}
                        \right\}.
 \tag{27}
\]

Equations (21) and (26) prove the normalized simultaneous estimate

\[
 \boxed{\quad
 \mathbb E_j^+
    \exp\left[t_0\sum_{x\in K}|\phi_x|^2\right]
                      \le B_+^{|K|}.
 \quad}                                                        \tag{28}
\]

All exterior links have been integrated with their complete reference
weight. There is no conditional assertion uniform over a fixed rough
exterior. The bound is uniform in depth, finite volume, allowed mass,
coarse holonomies, and the parameter domain (2), (19).

## 5. Exact complete strong-source factors on a union of collars

Use the common finite covariance attachment bound and h from the
complete strong-source proof. With its common positive coefficient
radius s, the cost per fine site is

\[
 576h^2e^{12s}M_fR^2[72S_1(e^{-\sigma})+288]^2(12R+1)^4.
 \tag{29}
\]

Counting complete side-three cells instead multiplies this by 81.
Write the resulting per-cell cost as

\[
 C_{\rm f}=
 46656h^2e^{12s}M_fR^2
                  [72S_1(e^{-\sigma})+288]^2(12R+1)^4.
 \tag{30}
\]

For any finite union Gamma of complete collars, keep the exact quadratic
compensator at every assigned fine site once. The product of these even
exponentials is the exponential of their sum before the common Gaussian
integration. Apply the source theorem once to that complete sum.
Its all-degree attachment norm is at most

\[
                              e^{C_{\rm f}|\Gamma|}.
 \tag{31}
\]

This is not a factorization of separate Gaussian expectations. The
complete shift contains both retained fields and original odd sources,
and every scalar, contact, and higher-degree coefficient remains.
Covariance attachments can extend beyond the geometric collar; their
support costs are included in the chosen common attachment constants.

Equation (31) is a pointwise compact-center coefficient majorant before
the remaining gauge integral. It therefore combines directly with
the actual simultaneous moment (28), without a fixed-exterior
probability estimate and without an inverse physical Pfaffian.
Differentiation of the normalized gauge reference with respect to
coarse complex parameters is a separate matter and is not asserted here.

## 6. The bosonic scalar budget and explicit soft-bad absorption

Let B be a chosen set of bad centers and Gamma its assigned complete
collar, with B contained in Gamma and

\[
                              |\Gamma|\le n|B|.
 \tag{32}
\]

The integer n must include the curvature-penalty enlargement, all
whitening or other assigned supports, and their actual multiplicities.
Fix it before the coupling. Let b_Gamma denote the entire scalar
factor assigned to this collar, including the exact gauge-reference
compensation and any assigned scalar interaction.

Here is the precise extra sufficient condition used in this section:
for a constant \(A\) fixed before the coupling and independent of the
volume, reference depth, and coupling on the stated common domain,

\[
 \left\|e^{b_\Gamma(\phi)}\right\|
 \le\exp\left[
       A|\Gamma|+\frac{t_0}{2}
                         \sum_{x\in\Gamma}|\phi_x|^2\right].
 \tag{33}
\]

For an unmarked real scalar this means its ordinary modulus. For
additional formal marks the displayed norm must include every required
coefficient, and the reference probability must be independent of those
marks. Marks which also change that probability require the separate
changing-measure estimate. It is a hypothesis on the exact assigned factor, not an
estimate inferred from its small-chart expansion.

Use the complete chordal soft-bad weight of a cell:

\[
 \begin{split}
 G_x&=\exp\left[
 -\left(\frac{\sum_{e\ {\rm in}\ x}
       \|\mathbf1-E_e^{-1}U_e\|^2}{g^2r^2}\right)^k\right],\\
 0\le1-G_x
 &\le\left(\frac{|\phi_x|^2}{4r^2}\right)^k,
                         \qquad k\ge1.
 \end{split}                                                    \tag{34}
\]

The second line follows from the exact chord bound
2 sin(g times the link length divided by four) at most g times the
link length divided by two, and 1 minus exp of minus a nonnegative
number at most that number.

For nonnegative y, the exponential series gives

\[
             y^k\le k!\left(\frac2{t_0}\right)^k
                                  e^{t_0y/2}.
 \tag{35}
\]

Multiply (34) and (35) for all centers in B, apply (33), and then use
the single simultaneous moment (28) on Gamma. The product of k
factorial terms is retained until the final elementary bound k!
at most k to the power k. With (31) this proves

\[
 \begin{split}
 &\left\|\mathbb E_j^+
      \left[
       e^{b_\Gamma}
       \prod_{x\in B}(1-G_x)
       \,(\text{complete common-Gaussian compensator})
      \right]\right\|\\
 &\quad\le
 e^{(A+C_{\rm f})|\Gamma|}B_+^{|\Gamma|}
                  \left[\frac{k!}{(2t_0r^2)^k}\right]^{|B|}\\
 &\quad\le
 \exp\left[
 \{n(A+C_{\rm f}+\log B_+)-k\log4\}|B|\right],
                   \qquad k\le\frac{t_0r^2}{2}.
 \end{split}                                                    \tag{36}

No independence of the bad centers under the correlated gauge measure
has been used. If A is negative, replacing it by its nonnegative part
only weakens the estimate.

Given any desired positive remaining penalty q, choose an integer

\[
 k\ge
 \max\left\{1,\,
 \left\lceil
 \frac{n(A+C_{\rm f}+\log B_+)+q}{\log4}
 \right\rceil\right\},\qquad
                         r^2\ge\frac{2k}{t_0}.
 \tag{37}
\]

Then (36) is at most exp of minus q times the number of centers.
This is a completely specified choice in terms of the common moment
constant. If r=g to the power minus one eighth and
k is the integer part of t_0 r squared divided by two, a sufficient
positive coupling restriction for a chosen integer on the right of
(37) is

\[
                    g\le\left[\frac{t_0}{2(k+1)}\right]^4,
 \tag{38}
\]

together with (2), (19). One may keep the chosen integer k fixed in
(34); (38) then leaves more moment reserve. Thus no threshold is chosen
after observing a volume, a depth, or a particular rough exterior.

For hard bad cells, defined by at least one link length |phi_e| at
least r, the corresponding witness union and (28) instead give

\[
 \exp\left[
 \left\{\log244+n(A+C_{\rm f}+\log B_+)
                      -\frac{t_0r^2}{2}\right\}|B|\right].
 \tag{39}
\]

The witness links are distinct because the cell decomposition assigns
each nonforest link once. Half of the moment budget pays their
thresholds and half pays (33).

### 6.1 Complete coarse-insertion coefficients at the same frozen reference law

One can retain every coefficient of the soft bad weight as well. This
is still an estimate against the fixed real reference law in (28);
derivatives of that law are not part of this subsection.

Use the elementary complex soft-weight lemma in section 2 of
[analytic_soft_partition.md](../../stage40_locality_20261124/background/analytic_soft_partition.md).
For a nonnegative real x and a complex z with
\(|z-x|\le\varepsilon\le1/(2k+1)\), it proves
\(|1-e^{-z^k}|\le e(x+\varepsilon)^k\).
The full twelve-coordinate variation of the chordal cell sum at outer
radius rho is at most \(216(e^{3\rho/2}-1)\). Choose

\[
 \begin{split}
 r^2&\ge2/t_0,\qquad
 k=\left\lfloor t_0r^2/2\right\rfloor,\\
 \rho&=\frac23\log\left(1+\frac{g^2}{432t_0}\right),\qquad
              s_{\rm bad}=\rho/2.
 \end{split}                                                    \tag{39a}
\]

The change in the argument of the kth power is at most
\(1/(2t_0r^2)\). This is at most \(1/(2k+1)\) because
\(2k+1\le t_0r^2+1\le2t_0r^2\).
Cauchy's coefficient sum at half the radius costs exactly \(2^{12}\).
Using the chord estimate in (34), and then the exponential series,
gives the pointwise complete coefficient estimate

\[
 \begin{split}
 \|1-G_x\|_{s_{\rm bad}}
 &\le2^{12}e
    \left[
      \frac{|\phi_x|^2/4+1/(2t_0)}{r^2}
    \right]^k\\
 &\le 2^{12}e^2
       \frac{k!}{(2t_0r^2)^k}
                         e^{t_0|\phi_x|^2/2}\\
 &\le 2^{12}e^2 4^{-k}e^{t_0|\phi_x|^2/2}.
 \end{split}                                                    \tag{39b}
\]

Shared coarse coordinates are handled by ordinary coefficient
convolution. Applying (28) to the entire selected set, once, proves
the law-matched bound

\[
 \boxed{\quad
 \mathbb E_j^+\prod_{x\in B}\|1-G_x\|_{s_{\rm bad}}
       \le[2^{12}e^2B_+4^{-k}]^{|B|}.
 \quad}                                                        \tag{39c}
\]

Reducing this radius to the common positive source/reference radius
only improves the estimate. The unit exponential in the second line
of (39b) is already the second factor e; no power of a link count is
hidden in \(B_+\), which is a whole-cell moment constant.

With the exact scalar hypothesis (33) and the complete common-Gaussian
strong factor, (36) becomes

\[
 \exp\left[
 \{12\log2+2+n(A+C_{\rm f}+\log B_+)-k\log4\}|B|\right].
 \tag{39d}
\]

Thus the integer condition (37) with the additional constant
\(12\log2+2\) supplies the same remaining penalty in this complete
coarse-insertion norm. All other qualifications of (36) remain:
this is a simultaneous integrated atom majorant, not intrinsic
analytic locality of the result under a changing correlated measure.

## 7. Why the scalar condition is not automatic

The exact gauge-reference change is

\[
 -\frac{S_j^+}{g^2}
    +\frac{S_j^+-S_j}{g^2}
    +(V_j)_\emptyset
             =-\frac{S_j}{g^2}+(V_j)_\emptyset.
 \tag{40}
\]

The scalar factor in (33) must retain that compensator on every
assigned support. A compact bound on its numerator alone gives a
collar cost divided by g squared. In contrast, with the displayed
choice r=g to the power minus one eighth, the available rough
penalty is a constant times g to the power minus one quarter.
For every positive constant D, their ratio is exactly

\[
                    \frac{D/g^2}{g^{-1/4}}
                                  =Dg^{-7/4}\longrightarrow+\infty.
 \tag{41}
\]

Therefore a bound of that form cannot establish (36) at small coupling.
The flat-chart cubic estimate for S_j^+ minus S_j does not extend it
to arbitrary rough fields. The source's small-chart counterexample
already shows that a small analytic input interaction alone cannot
supply a global scalar stability hypothesis.

The new unconditional result is the normalized reference estimate
(28), including its entire corrected Pfaffian and arbitrary reference
depth. Equations (31) and (36) add the exact full-source collar cost
and its explicit absorption under the stated scalar hypothesis.
They do not prove the hypothesis for the actual later interacting
family, do not supply connected spatial grouping or analytic
changing-measure coefficients, and do not normalize by a signed
physical retained Pfaffian. C12 and C13 remain partial; these interfaces
are still open.
