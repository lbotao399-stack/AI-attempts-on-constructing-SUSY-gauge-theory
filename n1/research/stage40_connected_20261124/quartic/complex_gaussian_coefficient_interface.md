# Complete coarse-coefficient perturbations of the real Gaussian forest

**Review correction, 24 November 2026:** the numerical active-inverse
estimate in section 3 supplies endpoint decay only. The support claims
in sections 4 and 6 require an additional functional-support construction
and must not be used on their own. The replacement is
[`finite_collar_gaussian_coefficients.md`](finite_collar_gaussian_coefficients.md),
which uses a finite local covariance polynomial and retains its exact
tail. This earlier note remains a numerical coefficient-density calculation,
not an accepted full-background locality theorem.

**24 November 2026. Author: GPT-6 Astra Pro, quartic agent.
Human operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This is the Gaussian coefficient interface for the next coarse-analytic
step. Its input is a complete connected Taylor-coefficient norm of the
actual precision perturbation. A pointwise holomorphic operator bound
alone is insufficient. The compact contour and its coefficient envelopes
must be matched separately before this result gives a varying-coarse-field
theorem.

The real complete compact theorem and C07 proof are unchanged. All new
work here is on a separate analytic interface.

## 1. Complete coefficient atoms and the real reference

Fix a real first-step reference from the proved domain, with
\[
 \frac1{6816}\mathbf1\le H\le25\mathbf1,\qquad C=H^{-1}.
 \tag{1}
\]
Let \(z\) denote the actual collection of commuting coarse Taylor
coordinates, at specified positive component radii. No coordinate is
omitted. Suppose the complex precision is the actual analytic matrix
\[
                         H(z)=H+\Delta H(z),\qquad\Delta H(0)=0 .
 \tag{2}
\]
It is symmetric in the complete real gauge indices. Each coefficient
of \(\Delta H\) is supplied as a sum of actual connected-support atoms,
containing both of its Gaussian endpoints and every coarse argument
on which it depends.

For a matrix coefficient family, its row norm in this note means:
fix a scalar initial Gaussian coordinate, sum over every final
coordinate, every Taylor coefficient with its prescribed radius
weight, and every declared connected-support label with weight
\(e^{b|Y|}\), and take the supremum. Take the maximum with the analogous
column norm. A rooted norm additionally sums all endpoints of atoms
whose declared supports contain a fixed fine vertex. These are absolute
scalar-entry coefficient sums. The full real gauge field has at most
twelve scalar coordinates at each fine vertex.

Let \(R_C\) and \(R_C^{\rm root}\) be actual row and rooted budgets for
the real covariance, including the connected support required at the
scope being claimed. Let \(d_H,d_H^{\rm root}\) be the corresponding
complete coefficient bounds of \(\Delta H\).
Products are formed at their actual summed endpoints; their connected
supports are united there. Consequently
\[
 \|AB\|_{\rm row}\le\|A\|_{\rm row}\|B\|_{\rm row},\qquad
 \|AB\|_{\rm root}\le
     \|A\|_{\rm root}\|B\|_{\rm row}
       +\|A\|_{\rm row}\|B\|_{\rm root}.
 \tag{3}
\]

At a fixed background, the covariance can always be assigned its
shortest connecting paths for a spatial estimate. Claiming full
background functional support instead requires its actual connected
coefficient atoms. The input distinction is retained in all conclusions.

## 2. Exact inverse and Gaussian determinant in the coefficient algebra

Put \(\theta_H=R_Cd_H\) and require \(\theta_H<1\).
The complete inverse is the convergent matrix series
\[
 C(z)=(H+\Delta H)^{-1}
       =C\sum_{n\ge0}(-\Delta H C)^n .
 \tag{4}
\]
Its nonconstant part \(\Delta C=C(z)-C\) therefore has row bound
\[
             d_C=\frac{R_C^2d_H}{1-\theta_H}.
 \tag{5}
\]
Marking the unique rooted factor in every product gives the explicit
rooted bound
\[
 \|\Delta C\|_{\rm root}
 \le
 \frac{R_C^{\rm root}\theta_H(2-\theta_H)
                         +R_C^2d_H^{\rm root}}
                         {(1-\theta_H)^2}.
 \tag{6}
\]
Every coefficient support is the actual connected union of its input
matrix atoms. Equations (4)--(6) sum all Taylor coefficients before any
volume-dependent supremum.

The Gaussian scalar normalization is retained exactly:
\[
 \log\frac{Z_{H+\Delta H}}{Z_H}
       =-\frac12\operatorname{Tr}\log(1+C\Delta H).
 \tag{7}
\]
The branch has value zero at \(z=0\).
The coefficient norm of its connected rooted atoms is at most
\[
 \frac{R_C^{\rm root}d_H+R_Cd_H^{\rm root}}
                                      {2(1-\theta_H)}.
 \tag{8}
\]
Indeed the root can be placed in any of the \(n\) factors of the
trace of \((C\Delta H)^n\); this cancels its exact \(1/n\).
There is no exterior-volume determinant bound in (8).
An unnormalized block output retains (7); a physical normalized
expectation cancels only the same actual source-free factor.

If additionally \(d_H<1/(2\cdot6816)\), every value on the declared
coarse polydisc has positive real precision at least
\(1/(2\cdot6816)\). The normalized complex Gaussian integral on the
unchanged real coordinate space is therefore well defined and
holomorphic there. No complex displacement of these Gaussian variables
is required by this lemma.

## 3. A uniform inverse budget for every active forest marginal

The following constants make the comparison uniform over the number
and shape of active activities. Keep
\[
 c_0=1/100,\quad p=340800/340799,\quad
 q=340800,\quad\delta_0=1/2322885984,
 \quad\kappa=1/3489792000 .
 \tag{9}
\]
The real covariance has the previously proved entry bound
\[
                         |C_{uv}|\le13632e^{-\kappa\operatorname{dist}(u,v)}.
 \tag{10}
\]
For a block forest and any union of its active coordinates set
\(\Sigma_T=(C-c_0\mathbf1)_T\), restricted to that union.
Its eigenvalues are at least \(1/25-c_0=3/100\).
All its off-diagonal absolute entries are bounded by (10).
Define the finite lattice sum
\[
 S_t=\left(\frac{1+e^{-t}}{1-e^{-t}}\right)^4
\]
and the explicit positive constants
\[
 A_1=\frac{48\cdot13632}{\kappa}S_{\kappa/4},\qquad
 \tau=\min\{\kappa/2,\;3/(200A_1)\}.
 \tag{11}
\]
The first exponential commutator moment of \(\Sigma_T\) at
exponent at most \(\kappa/2\) is at most \(A_1\).
This follows from
\[
 d\,e^{-\kappa d/2}\le(4/\kappa)e^{-\kappa d/4}
\]
and the complete count of twelve scalar coordinates per fine vertex.
Exponential conjugation by \(\tau\) changes \(\Sigma_T\) by norm
at most \(3/200\). Hence
\[
 |(\Sigma_T^{-1})_{uv}|
                         \le(200/3)e^{-\tau\operatorname{dist}(u,v)}.
 \tag{12}
\]
This proof applies to arbitrary active subsets and cut geometries.
It uses their principal covariance gap, not a presumed local form of
their marginal precision.

Choose \(0<b\le\tau/2\). Assign the connecting paths of (12) when
forming the active Gaussian comparison. A sufficient complete
path-weighted row bound is
\[
                      R_\Sigma=800e^b S_{\tau-b}.
 \tag{13}
\]
The factor \(e^b\) accounts for the endpoints in the path cardinality.
All these constants are independent of volume and of the active family.

## 4. The normalized complex Gaussian density coefficient bound

Forest multiplication and restriction cannot increase the nonnegative
scalar-entry coefficient majorant of \(\Delta C\). Consequently its
perturbation of every active \(\Sigma_T\) has row bound at most \(d_C\).
Put
\[
 \theta=R_\Sigma d_C,\qquad
 \eta=\frac{R_\Sigma^2d_C}{1-\theta},\qquad
 s_{\rm tilt}=\frac{4p\eta}{\delta_0},
 \qquad\theta<1 .
 \tag{14}
\]

The exact normalized density relative to the real
\(\gamma_{\Sigma_T}\) is
\[
 \det(1+\Sigma_T^{-1}\Delta C_T)^{-1/2}
 \exp\left[-\frac12\psi^T
       \big((\Sigma_T+\Delta C_T)^{-1}-\Sigma_T^{-1}\big)\psi\right].
 \tag{15}
\]
Here \(D\) is the number of actual active scalar Gaussian coordinates.
The full Taylor/support coefficient norm of the first factor is at most
\((1-\theta)^{-D/2}\).
To prove this, expand its logarithm in closed matrix chains; each trace
has absolute coefficient norm at most \(D\theta^n\).
The nonconstant precision in the second factor has symmetric absolute
coefficient row and column sums at most \(\eta\), by its Neumann series.
Thus its quadratic coefficient norm is at most \(\eta|\psi|^2/2\).
Submultiplicativity proves the pointwise complete-coefficient bound
\[
 \boxed{\qquad
 \|d\gamma_{\Sigma_T+\Delta C_T}(\psi)\|_{\rm coefficients}
 \le (1-\theta)^{-D/2}
                  e^{\eta|\psi|^2/2}\,d\gamma_{\Sigma_T}(\psi).
 \qquad}                                                  \tag{16}
\]

This is an absolute sum of all canonical Taylor coefficients with their
support labels. It is stronger than an absolute-value inequality at
one complex parameter. The power \(D\) counts only active coordinates.
It is never replaced by the full exterior volume.

Each extra connected chain in (15) contains an active endpoint.
Its support is retained when the coefficient exponential is expanded.
If it is a scalar trace chain, that endpoint closes the chain; if it
is a quadratic chain, its two endpoints are the displayed active
coordinates. No unanchored background support is added.

## 5. Positive cuts, full sources, and hard cutoff tests after the comparison

Suppose the actual complex activities supply coefficientwise envelopes
of the form used in the real Gaussian theorem,
\[
 |F_{i,\zeta}(\phi_i)|
       \le b_{i,\zeta}e^{\phi_i^TV_i\phi_i/2}
                 \prod_{b\in B_i}\mathbf1_{\{\text{block }b\text{ bad}\}},
 \qquad
             \sum_\zeta(\text{weight})\,b_{i,\zeta}\le b_i ,
 \tag{17}
\]
with the same simultaneous real positive-cut bound.
These envelopes include their complete coarse Taylor coefficients and
all retained/original sources. A coarse contour construction must prove
(17) for its actual activities; it is not supplied by (16).

Convolve in the unchanged independent real Gaussian
\(\xi\) of covariance \(c_0\mathbf1\). Use the complex Gaussian
of covariance \(\Sigma_T+\Delta C_T\) for \(\psi\).
The algebraic forest identity still holds, with the complete
coefficient entries of \(C(z)\) on each forest edge. Apply (16), and
place its extra factor \(e^{\eta|\psi|^2/2}\) in the same \(L^p\)
factor as the activities.

After the original positive-cut tilt, the joint precision of \((\xi,\psi)\)
is at least \(\delta_0\mathbf1/4\). This is the exact square-completion
and Schur-complement calculation in the whole-tensor note. The additional
quadratic form \(p\eta|\psi|^2\) is at most \(s_{\rm tilt}\) times
that joint precision. If \(s_{\rm tilt}<1\), its extra determinant
cost is therefore at most
\((1-s_{\rm tilt})^{-D/2}\).
It has rank at most \(D\), not twice that number.

Moreover the covariance of \(\phi=\xi+\psi\) in the further tilted
law is bounded by
\[
                   [(1-s_{\rm tilt})\delta_0]^{-1}\mathbf1 .
 \tag{18}
\]
This follows from the quadratic-form comparison before taking the
\(\phi\) marginal, so it does not lose an unnecessary additional
factor of sixteen.

For a hard test block of real dimension \(d_b\), the same exponential
Markov argument consequently gives the charge
\[
         2^{d_b/(2p)}
          \exp\left[-\frac{(1-s_{\rm tilt})\delta_0R^2}{4p}\right].
 \tag{19}
\]
The coordinate Wick factorials remain exactly \(\sqrt{\nu_i!}\):
their \(L^q\) factor concerns only the independent \(\xi\) coordinates,
which are unchanged by this comparison.

Thus the real all-order message proof applies with complete
coefficient covariance entries on its edges and activity weights
\[
 \boxed{\begin{aligned}
 w_i^{\rm complex}={}&b_i
       340799^{\,\operatorname{rank}(V_i)/(2p)}
       (1-\theta)^{-D_i/2}
       (1-s_{\rm tilt})^{-D_i/(2p)}\\
 &\times\prod_{b\in B_i}
       2^{d_b/(2p)}
       \exp\left[-\frac{(1-s_{\rm tilt})\delta_0R^2}{4p}\right].
 \end{aligned}}                                           \tag{20}
\]
Here \(D_i\) is its actual scalar Gaussian coordinate count.
The rank cost still belongs only to its original positive cut.
Every factor in (20) is obtained after complete coefficient summation
in the explicitly stated order.

## 6. A genuinely small support loss and complete root placement

The extra coefficient-density cost per active coordinate in (20) is
\[
 \ell=-\frac12\log(1-\theta)
                 -\frac1{2p}\log(1-s_{\rm tilt}).
 \tag{21}
\]
For any chosen support reserve \(0<\omega\le1\), the explicit sufficient
coefficient conditions
\[
 \boxed{\quad
 \theta\le
 \min\left\{\frac14,\frac{\omega}{24},
                   \frac{\omega\delta_0}{192pR_\Sigma}\right\}
 \quad}                                                   \tag{22}
\]
give \(s_{\rm tilt}\le\omega/24\) and \(\ell\le\omega/12\).
Indeed \(\eta\le2R_\Sigma\theta\), while
\(-\log(1-t)\le2t\) for \(0\le t\le1/2\).
Since \(D_i\le12|Y_i|\), their entire additional cost is at most
\(e^{\omega|Y_i|}\).
It can therefore be paid by a declared support reserve of size
\(\omega\), however small that fixed positive reserve is.
This replaces the large support loss of an unrelated product Gaussian
domination.

There are also the actual added supports of the matrix chains in (15).
Their coefficient weights were already paid at exponent \(b\) in
(14)--(16). They remain connected to an active endpoint. To root the
output at a vertex occurring only in one of these additional supports,
reserve a further exponent \(\beta>0\). A connected support containing
an original activity anchor \(y\) and the root \(x\) has cardinality at
least \(\operatorname{dist}(x,y)+1\). A bound at the stronger support
exponent therefore gives the weaker rooted bound multiplied by at most
\[
                    S_\beta=
            \left(\frac{1+e^{-\beta}}{1-e^{-\beta}}\right)^4 .
 \tag{23}
\]
Choose one original anchor deterministically for each connected
component and sum that reserved factor over all possible anchors.
This retains roots lying inside a matrix-chain background support.
It is not an inference of functional locality from endpoint decay:
the input connected coefficient atoms and their complete support weights
were assumed and used before this conversion.

The remaining rooted-tree and hard-core Mayer inequalities are exactly
those of the real coordinate-factorial theorem, with its covariance
budgets replaced by the complete coefficient budgets from (4)--(6),
its weights replaced by (20), and the displayed support reserves kept.
All limits are taken in the complete even coefficient algebra. The
normalizing logarithm is consequently the actual analytic logarithm
of that coefficient-valued integral once these numerical smallness
conditions and the physical matching (17) have been verified.

## 7. Concrete data required from the compact contour

The sufficient input is now precise:

1. The actual precision variation has connected canonical coefficient
   atoms as in (2), with finite row and rooted budgets in (3), including
   every coarse argument.
2. Its row budget makes \(\theta_H<1\), the real precision positive,
   and the induced \(d_C\) in (5) satisfy (22).
3. The actual contour, compact kernel normalizers, source density and
   Jacobian have the coefficientwise envelopes (17), with their complete
   supports and the same compatible-family positive cut labels.
4. Their final rooted activity sum, after the explicit costs (20),
   meets the two numerical coordinate-message and Mayer inequalities.

Each is a coefficient statement, not merely a supremum over complex
coarse values. The current fixed-real C07 result does not require this
additional interface. A C12/C13 varying-coarse application may use it
only after the contour and actual connected coarse-coefficient data
have been supplied and independently reviewed.
