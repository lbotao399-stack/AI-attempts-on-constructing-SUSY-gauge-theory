# Actual stationary centering and the complete curvature-current source

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, agent curved_step.
Task: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72),
Wilson–Majorana, bounded C14/C15 continuation.
Input: canonical commit 8316bf4e302d1e3c734f433907e174c983628666,
tree 14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.
Scope: this step directory. No scoring or acceptance change.

**Results.** The full stationary source is an exact translation of the
original elementary sources, with explicit mixed and quadratic contacts.
The remaining physical current, including its factor \(1/g\), has a
complete coefficient-energy bound uniform in the coupling and volume.
Its original finite guard, remote coarse coefficients and all source
degrees are included. An explicit positive source radius gives an
arbitrarily small charged primitive mark. This does not bound the
unintegrated stationary translation at a fixed source radius.
The companion [counterexample](stationary_current_radius_obstruction.md)
shows why that distinction is necessary.

The actual physical current is the one in
[current_and_ward.md](../../../stage30_20261124/wilson/ward/current_and_ward.md),
equations (4)–(5). The terminal reference energy estimate in
[terminal_curvature_energy.md](../terminal_curvature_energy.md) concerns
the retained reference current. Neither result identifies that current
with the transported original fine current.

## 1. The stationary action and every scalar factor

Use the original fine forest change and its 244 independent compact
nonforest links per coarse cell. All 80 forest Haar variables remain.
The full adjoint rotation of every Majorana spinor has determinant one;
the fermion average is the actual constant 81-site map \(Q_0\).
The elementary-source orbit matrix \(F_R\) is independent of the
nonforest link variables.

The notation \(\mathcal S_0(U;\bar U)\) denotes the complete first
Wilson gauge action plus its four dimensionless normalized gauge-kernel
potentials per cell. For its actual stationary mean \(U_*(\bar U)\),
write
\[
 U_e=U_{*,e}\exp(i v_e\cdot\sigma/2),\qquad v=g\phi .
 \tag{1}
\]
The mean and its complete coarse coefficient supports are those in
[all_depth_stationary_mean.md](../../../stage40_connected_20261124/compact/all_depth_stationary_mean.md),
applied to the first physical reference. In particular this is the
stationary equation for the stated action. It is not the stationary
equation for an unspecified later interacting output.

For an original scalar atom \(s_\ell\), let \(s_{\ell,n}(\phi)\)
mean its entire homogeneous fine Taylor degree \(n\), at \(U_*\),
with the factorial already included in its coefficient. Then
\[
\begin{split}
 \frac{\mathcal S_0(U_*e^{ig\phi\cdot\sigma/2};\bar U)}{g^2}
 ={}&\frac{\mathcal S_0(U_*;\bar U)}{g^2}
   +\frac1g\sum_\ell s_{\ell,1}(\phi)
   +\frac12\phi^T H_v\phi
   +\sum_{n\ge3}g^{n-2}\sum_\ell s_{\ell,n}(\phi),\\
 &\sum_\ell s_{\ell,1}(\phi)=0 .
\end{split}                                                    \tag{2}
\]
The equality in the second line is the complete stationary equation.
An individual \(s_{\ell,1}\) need not vanish. Deleting positive factors
and subsequently claiming that their remaining linear terms cancel
would change (2). Original compact cuts are made in the exact centered
identity, with their compensations retained.

The matrix \(H_v\) is the complete stationary Hessian, containing all
732 real nonforest coordinates per cell. The coarse analytic compact
theorem instead uses the local real staircase Hessian \(H_E(0)\).
Its exact identity is
\[
 \mathcal S_0(z,F_{A(z)}(Ee^{iv\cdot\sigma/2}))
       -\mathcal S_0(z,U_*(z))
       =S_E(v)+\sum_\ell Q_\ell(z,v).
 \tag{3}
\]
Consequently its entire homogeneous fine quadratic difference is
\[
 \sum_\ell Q_{\ell,2}(z,\phi)
       =\frac12\phi^T[H_v(z)-H_E(0)]\phi .
 \tag{4}
\]
It is independent of \(g\) after \(v=g\phi\); a moving curvature
domain makes its coefficient budget small but does not turn it into
an odd \(g\)-term. One can retain (4) as an even primitive background.
Equivalently, the exact finite Gaussian identity is
\[
 \int d\mu_{H_E(0)}(\phi)\,
 e^{-\frac12\phi^T(H_v-H_E(0))\phi}
 =\left[\frac{\det H_E(0)}{\det H_v}\right]^{1/2}.
 \tag{5}
\]
This identity by itself is not a new coefficient-support estimate.
All its coarse dependencies must still be represented by the complete
\(Q_\ell\) coefficients or the existing connected inverse theorem.

For clarity the complete external scalar and fermion factor in the
stationary Gaussian representation is
\[
\begin{split}
 &\left[\frac{e^{4/g^2}}{Z(4/g^2)}\right]^{4V_c}
 \frac{g^{732V_c}(2\pi)^{366V_c}}{(16\pi^2)^{244V_c}}
 e^{-\mathcal S_0(U_*;\bar U)/g^2}\det(H_v)^{-1/2}\\
 &\qquad{}\times
 3^{-6V_c}\frac{\operatorname{Pf}(CL_*)}{\operatorname{Pf}C}
 \exp\!\left[-\frac12\chi^TC
        (3\mathbf1-3Q_0G_*Q_0^\dagger)\chi\right],\\
 &L_*=D_W(m;U_*)+Q_0^\dagger Q_0,\qquad G_*=L_*^{-1},\\
 &Z(t)=\sum_{n\ge0}\frac{(t^2/4)^n}{n!(n+1)!}.
\end{split}                                                    \tag{6}
\]
Here \(V_c\) is the actual number of coarse sites. Equation (6) is
[complete_reference_budget.md](../../../stage40_connected_20261124/extraction/complete_reference_budget.md),
equations (1)–(5), with the full source factor still to be included.
Inserting (11) below replaces the displayed fermionic factor in (6);
it does not multiply a second copy of that factor.
The complete additive-coordinate Jacobian obeys
\[
 -\frac12\operatorname{Tr}\Log H_v
 =-\frac12\operatorname{Tr}\Log H_u+\sum_e\log J(u_{*,e}),
 \qquad
 J(u)=\left[\frac{\sin(|u|/2)}{|u|/2}\right]^2 .
 \tag{7}
\]
Thus the stationary Haar factor is counted exactly once. In (1) the
remaining Haar density is \(J(g\phi)\), which is even in \(\phi\).
In the guarded staircase version the whole pullback determinant also
remains; its transition atoms lie on the original rough guards.

## 2. Exact physical-source translation before any averaging

Write \(S(U,\lambda)\) for the complete list of the four original
spinor currents, at every fine site:
\[
 S_\mu(x;U,\lambda)
 =-\gamma^{\rho\sigma}\gamma_\mu
          \operatorname{tr}_{\mathbf2}
                    [F_{\rho\sigma}(x;U)\lambda(x)],
 \quad
 F_{\rho\sigma}(x;U)
 =\frac18\sum_{p\in\mathrm{clover}_{\rho\sigma}(x)}
                         (U_p-U_p^{-1}).
 \tag{8}
\]
Every spinor index in (8) remains a full spinor index. The source
\(\zeta\) is an independent odd variable for every output component
in this list. The physical source term is \(\zeta^T S(U,\lambda)/g\).
The linear map \(S_*\) is defined by \(S_*\lambda=S(U_*,\lambda)\).

Define the translated elementary-source column by the exact identity
\[
 F_R^T\eta'=F_R^T\eta+\frac1gS_*^T\zeta .
 \tag{9}
\]
The orbit rotation \(F_R\) is invertible on the whole original
fine spinor-color space, so (9) defines all of \(\eta'\). Then
\[
 \eta^TF_R\lambda+\frac1g\zeta^TS(U,\lambda)
 =\eta'^TF_R\lambda+
     \frac1g\zeta^T[S(U,\lambda)-S(U_*,\lambda)] .
 \tag{10}
\]
This changes neither the current normalization nor a source coefficient.
In particular \(\eta'\) is a background-dependent substitution in the
original generating polynomial, not an independent adjustable source.

The exact complete stationary Majorana integral is
\[
\begin{split}
 &\frac{\operatorname{Pf}(CL_*)}{\operatorname{Pf}C}
 \exp\!\left[
 -\frac12\chi^TC(3\mathbf1-3Q_0G_*Q_0^\dagger)\chi
 +\sqrt3\,\eta'^TF_RG_*Q_0^\dagger\chi
 -\frac12\eta'^TF_RG_*C^{-1}F_R^T\eta'
 \right].
\end{split}                                                    \tag{11}
\]
The new terms in its exponent are exactly
\[
\begin{split}
 &\frac{\sqrt3}{g}\zeta^TS_*G_*Q_0^\dagger\chi
 -\frac1g\eta^TF_RG_*C^{-1}S_*^T\zeta\\
 &\hspace{22mm}
 -\frac1{2g^2}\zeta^TS_*G_*C^{-1}S_*^T\zeta .
\end{split}                                                    \tag{12}
\]
The last term is the complete coincident and separated source contact.
Both mixed terms and every coefficient of the exponential of (12)
remain. The antisymmetry of \(G_*C^{-1}\) gives the displayed mixed
contact sign.

When interactions are integrated as well, their exact fermion shift is
\[
 \lambda=\psi+\sqrt3\,G_*Q_0^\dagger\chi
                 -G_*C^{-1}F_R^T\eta'
 =\psi+\sqrt3\,G_*Q_0^\dagger\chi
                 -G_*C^{-1}F_R^T\eta
                 -\frac1gG_*C^{-1}S_*^T\zeta .
 \tag{13}
\]
Every occurrence of \(\lambda\) in the hopping interaction, centered
current and higher input polynomial receives this full substitution.
The scalar Pfaffian in (11) is not divided out of a separate marked
expectation.

## 3. Uniform constants for the centered current

Keep the complete first-step coarse domain and guard constants in
[coarse_composition_and_guard_support.md](../../../stage40_connected_20261124/extraction/coarse_composition_and_guard_support.md)
and
[guarded_compact_majorana_atoms.md](../../../stage40_connected_20261124/extraction/guarded_compact_majorana_atoms.md).
Use their \(C_{\rm guard}\), \(s_{\rm aux}\), and stronger inverse
budgets \(\Lambda_{\rm row},\Lambda_{\rm root}\). Shrink their positive
support exponent \(a\), if necessary, to have all these bounds at
fine support exponent at least \(1024a\). Choose
\[
\begin{split}
 &s=\min\{r_1/16,s_{\rm aux}/2\},\qquad r_1=10^{-6},\\
 &\Lambda=\max\{1,C_{\rm guard}
                 (\Lambda_{\rm row}+\Lambda_{\rm root})\},\\
 &h_{\rm fine}=1+\sqrt{2\Lambda}
                    +\Lambda(432\sqrt3+1),\\
 &B_S=2^{40}e^{2^{23}a}C_{\rm guard}h_{\rm fine}e^{24s}.
\end{split}                                                    \tag{14}
\]
These constants are fixed before \(g\), the coarse field and volume.
The full inverse bounds hold on \(|m|\le1/2592\); hence the same
\(h_{\rm fine}\) applies on the closed complex mass disk used below.
This is a complete inverse bound including stationary constant atoms,
not an entrywise estimate with their background dependence suppressed.

Here is an explicit count supporting the deliberately enlarged last
constant. Each of the four currents has six curvature planes.
For a full unitary four-by-four Clifford product the sum of absolute
entries is at most eight. Each of the three curvature components is
bounded by twice its two-by-two matrix norm. Their total factor is
\(4\cdot6\cdot3\cdot2\cdot8=1152\).
There are four clover words, each of length four. A fine component
radius \(s\) gives word majorant \(e^{6s}\); independent coarse,
mean and fluctuation slots fit inside \(e^{24s}\).
The local source is placed in the full radius-five cell box about its
original fine-site anchor. Each clover leaf lies within one neighboring
cell, and the scalar contour theorem places all guards of its four
links inside a radius-three cell box about that leaf. Their union fits
inside this larger radius-five box.
There are at most \(81\cdot11^4=1185921\) possible source anchors
whose guards meet one fine coordinate, and at most
\(732\cdot11^4=10717212\) real integration coordinates per guard.
The guard contains at most \(81\cdot11^4=1185921\) fine sites.
Its weight \(e^{4a|Y|}\) is below \(e^{2^{23}a}\).
The integer \(2^{40}\) exceeds the product of the displayed local,
incidence, two-endpoint, centering and root-marking factors.
The complete stationary substitution and roots in its remote
coefficients are paid by \(C_{\rm guard}\), exactly as in the cited
composition theorem. They do not add new fine integration coordinates.

For one actual fine guard, let \(z\) be the maximum absolute original
real component of \(\phi\) there. Let \(r_\zeta\) be a common radius
for every current-source coordinate. The complete coefficient norm
below includes the fine fermion radius \(h_{\rm fine}\), all current
spinor components, all original coarse coefficients and their actual
connected supports.

On the centered GOOD chart, where \(gz\le r\le s/2\), write
\(S_n(\phi,\lambda)\) for the complete fine homogeneous degree \(n\)
of \(S(U_*e^{iv\cdot\sigma/2},\lambda)\). Then
\[
\begin{split}
 \frac{S(U_*e^{ig\phi\cdot\sigma/2},\lambda)-S_*\lambda}{g}
   &=S_1(\phi,\lambda)
                   +\sum_{n\ge2}g^{n-1}S_n(\phi,\lambda),\\
 \left\|\frac{\zeta^T(S(U)-S_*)\lambda}{g}\right\|
   &\le\frac{2B_Sr_\zeta}{s}\,z,\\
 \left\|\frac{\zeta^T(S(U)-S_*)\lambda}{g}
                        -\zeta^TS_1(\phi,\lambda)\right\|
   &\le\frac{2B_Sr_\zeta}{s^2}\,g z^2 .
\end{split}                                                    \tag{15}
\]
The notation \(S(U)-S_*\) in the last two lines denotes the
difference of the corresponding full linear maps in \(\lambda\).
The first line is an identity of the entire convergent series.
The estimates sum every coefficient before any Gaussian integral.

The linear bound in (15), with the same enlarged constant, also
holds on the entire guarded compact cycle. Indeed for a real link
path \(U_*e^{itv\cdot\sigma/2}\), Duhamel differentiation places
one generator between unitary factors. A four-link word therefore
has variation at most one half the sum of its four link angles.
No exponential of a principal compact angle enters this bound.

For the actual guarded path
\(F_A(Ee^{iv\cdot\sigma/2})\), compare first with
\(e^AEe^{iv\cdot\sigma/2}\), then with \(e^AE\).
The first difference contains \((\chi_e-1)A_e\). It is zero when
the entire original guard is GOOD. Otherwise one original guard
link has length at least \(r_1/4\), so the full difference is
bounded by \(4\|A_e\|\max_{f\in W_e}|v_f|/r_1\).
The simultaneous absolute-mean bound, including every constant
coefficient, is \(\|A_e\|\le r_1/16\).
This costs at most a further fixed unit multiple of the same
guard maximum. Complete coarse coefficients follow by the marked
substitution bound; their root factor is already in (14).
Thus the whole compact centered current has the same
coefficient-energy envelope in (15). This includes the transition
region where the source has its full guarded pullback.

## 4. Entire source exponential and a quantitative primitive mark

Use the first-step strong-cut constants
\[
 h=\frac1{6816},\qquad q=1417728,\qquad
 p=\frac q{q-1},\qquad
 \delta_0=\frac1{13632(q-1)}.
 \tag{16}
\]
Allocate a separate weak source reserve
\[
\begin{split}
 \kappa_S=\min\left\{
  \frac{\delta_0}{4096p\cdot1185921},
  \frac{\delta_0}{16\cdot10717212},
  \frac{h}{128\pi^2\cdot1185921}\right\},\\
 M_{\rm rank}=(q-1)^{10717212/(2p)},\qquad
 t_S=\frac{2B_Sr_\zeta}{s}.
\end{split}                                                    \tag{17}
\]
One original current-source exponential is attached to each fine
site; its four currents and all spinor sources are inside that one
factor. It is selected once. The weak matrix
\(2\kappa_S I_{W_x}\) then has individual trace at most
\(\delta_0/8\), simultaneous sum after multiplication by \(p\)
at most \(\delta_0/2048\), and compact energy growth at most
\(h\sum_e|v_e|^2/(128\pi^2g^2)\).
These use respectively the dimension and incidence counts in (14).
They fit the unused strict reserves of the compact component.
Remote mean supports do not change these ranks or incidences.

Let \(A_x\) denote just the centered source exponent in (10) at
one original source site. It is even in the combined source and
fine Majorana algebra. Equation (15) gives the separate coefficient
majorant \(t_Sz\). The complete ordered exponential and its
source-strength derivative obey
\[
\begin{split}
 \|e^{A_x}-1\|_{\rm root}
       &\le t_S z e^{t_Sz},\\
 \left\|\left.\frac{\partial}{\partial u}
               (e^{uA_x}-1)\right|_{|u|\le1}\right\|_{\rm root}
       &\le(t_Sz+t_S^2z^2)e^{t_Sz}.
\end{split}                                                    \tag{18}
\]
The extra factor in the second line counts both the derivative mark
and the root mark. For example the positive ordered-list sum is
\(\sum_{n\ge1}n^2(t_Sz)^n/n!
 =(t_Sz+t_S^2z^2)e^{t_Sz}\).
Thus (18) does not assume a supremum after the coefficient sum.

The elementary identities
\[
 t_Sz\le\frac{\kappa_Sz^2}{4}+\frac{t_S^2}{\kappa_S},
 \quad
 \sup_{z\ge0}ze^{-\kappa_Sz^2/4}
       =\sqrt{\frac2{e\kappa_S}},
 \quad
 \sup_{z\ge0}z^2e^{-\kappa_Sz^2/4}
       =\frac4{e\kappa_S}
 \tag{19}
\]
prove the following complete charged bounds, before any integration:
\[
\boxed{\begin{split}
 \epsilon_{\rm source}
 &\le M_{\rm rank}\,
      t_S\sqrt{\frac2{e\kappa_S}}\,e^{t_S^2/\kappa_S},\\
 \epsilon_{\rm source}^{\rm mark}
 &\le M_{\rm rank}
 \left[t_S\sqrt{\frac2{e\kappa_S}}
                    +\frac{4t_S^2}{e\kappa_S}\right]
                                      e^{t_S^2/\kappa_S}.
\end{split}}                                                  \tag{20}
\]
The Gaussian envelope is \(e^{\kappa_S z^2/2}\), dominated by the
original diagonal guard matrix in (17). For compact coordinates
it is the corresponding factor
\(e^{\kappa_S\sum_{e\in W_x}|v_e|^2/(2g^2)}\).
It is paid inside the same compact integral. In particular the crude
bound \(e^{\mathrm{constant}/g}\) is not inserted into an assumed
fixed global supremum cap.

For a specified positive primitive allowance \(\epsilon\), the explicit
choice
\[
\boxed{\quad
 0<r_\zeta\le
 \min\left\{
 \frac{s\sqrt{\kappa_S}}{8B_S},
 \frac{\epsilon s}{8B_SM_{\rm rank}}
                       \sqrt{\frac{e\kappa_S}{2}}
 \right\}
 \quad}                                                       \tag{21}
\]
makes both quantities in (20) at most \(\epsilon\).
Indeed \(t_S\le\sqrt{\kappa_S}/4\);
the bracket in the marked bound is at most twice its first term,
and \(e^{t_S^2/\kappa_S}<2\).
Every radius in (21) is positive and independent of \(g\) and volume.
This is a proved bound for the centered original fine current.

On the moving fine cutoff \(r(g)=r_cg^{3/4}\), its extra compact
charge has already been paid by (17). The original rough event still
has a strictly positive coefficient multiplying \(1/\sqrt g\).
No new rough event or extra collar rank is associated with a remote
coarse source coefficient.

## 5. The stationary part and background-dependent source weights

The first term in (10) has no Gaussian fluctuation energy. In the
complete elementary-source norm it costs the actual coefficient
map
\[
 \frac{r_\zeta}{g}F_R^{-T}S_*^T .
 \tag{22}
\]
It must be included either in the full elementary-source substitution
budget, or in a separately proved physical background energy bound.
The terminal estimate in the companion note implements the latter
only for its stated retained-reference observable.

For a concrete sufficient source weight, let \(B_*(\bar U)\) be
the larger of the row, column and rooted complete coefficient sums
of \(F_R^{-T}S_*^T\), at the existing support weight; all source
and Majorana radii are excluded from this matrix budget. It is an
actual matrix bound, computed by the same complete composition as
(14), with \(h_{\rm fine}\) divided out.
If the original elementary-source budget has unused amount \(N\),
then
\[
 r_\zeta(\bar U,g)\le\frac{N g}{B_*(\bar U)+g}
 \quad\Longrightarrow\quad
 \frac{r_\zeta B_*(\bar U)}g\le N .
 \tag{23}
\]
The minimum of (21) and (23) is a usable positive source weight
for the full substitution and the centered energy mark.
Equation (23) is a norm selection, not a removal or a redefinition
of the physical source in (8).

The stationary force bound in the mean theorem gives
\(\|u_*\|_{\rm root}\le2B_C\mathcal M_F(\delta+12\rho)\).
Telescoping the four complete plaquette words gives, with the same
enlarged local and root constants,
\[
 B_*(\bar U)\le
 \frac{B_S}{h_{\rm fine}}\,
        (1+8B_C\mathcal M_F)(\delta+12\rho).
 \tag{24}
\]
The staircase curvature contributes \(\delta+12\rho\);
the four mean insertions contribute at most \(4\|u_*\|_{\rm root}\).
This includes constant mean atoms. If both parameters in (24)
are scaled by \(g^{3/4}\), the upper bound in (22) is a fixed
constant times \(r_\zeta g^{-1/4}\).
The counterexample proves this loss is attained by an actual first
stationary current coefficient. Uniformity of the centered estimate
does not pay that deterministic loss.

## 6. Why physical-source parity has a different leading functional

After (2), (9) and (15), the complete leading Gaussian exponent
contains
\[
 -\frac12\phi^TH_v\phi
 -\frac12\lambda^TCL_*\lambda
 +\sqrt3\,\chi^TCQ_0\lambda-\frac32\chi^TC\chi
 +\eta'^TF_R\lambda+\zeta^TS_1(\phi,\lambda).
 \tag{25}
\]
The last term is linear in \(\phi\). It is present at order zero
in \(g\). Let its full coefficient column in \(\phi\) be
\(\partial_\phi[\zeta^TS_1(\phi,\lambda)]\).
It is an even nilpotent column in the original source/Majorana
algebra. The exact Gaussian integral over \(\phi\) produces
\[
 \exp\!\left[
 \frac12
 \bigl(\partial_\phi[\zeta^TS_1]\bigr)^T
 H_v^{-1}\partial_\phi[\zeta^TS_1]\right].
 \tag{26}
\]
This retains the whole source-degree-two, fine-fermion-degree-two
contact and its full exponential. All inverse supports in (26)
must remain in the physical source dictionary.

The order-\(g\) insertion in this reorganized Gaussian functional is
exactly
\[
 -\sum_\ell s_{\ell,3}(\phi)
 -\frac12\lambda^TC
           \bigl(D_W(U_*e^{iv\cdot\sigma/2})\bigr)_1(\phi)\lambda
 +\zeta^TS_2(\phi,\lambda).
 \tag{27}
\]
Finite-\(g\) normalized-kernel coefficients are used throughout.
The first two summands are odd in \(\phi\), the third is even.
Moreover Gaussian completion of (25) shifts \(\phi\) by
\[
 H_v^{-1}\partial_\phi[\zeta^TS_1].
 \tag{28}
\]
Consequently the elementary-source identity
\(D_PW(P_0)[P_1]=0\) is not available for (25). For example the
exact one-coordinate identities, for covariance \(c>0\) and any
even nilpotent \(j\), are
\[
 \int d\mu_c(\phi)\,e^{j\phi}\phi
       =cj\,e^{cj^2/2},\qquad
 \int d\mu_c(\phi)\,e^{j\phi}\phi^3
       =(3c^2j+c^3j^3)e^{cj^2/2}.
 \tag{29}
\]
These are full finite polynomial equalities. They exhibit the
source terms created by the exact Gaussian translation; they do
not assert that a particular sum of physical Ward diagrams is
nonzero. Proving a cancellation of the entire marked expression
(27), with (25), is a separate physical calculation.

The elementary-source \(g^2\) theorem is therefore not strengthened
here to a physical-current \(g^2\) theorem. The proved improvement
is the usable all-degree source energy mark (20) and the exact
leading physical dictionary (9)–(13), (25)–(28).

## 7. Complete output and mass scope

All terms (6), (11), (12), (26), (27), their nonlinear remainders,
and every compact complement contribution belong to the same
physical output. Apply the existing 68 tests only to that whole
output: one vacuum coefficient; all twenty-one clover-plane pairs;
all six full-spinor mass matrices; and all forty full-spinor
first-derivative operators. The remainder is the exact full output
minus those 68 reconstructed representatives. It includes every
physical source term, every higher Grassmann degree, every higher
gauge coefficient and all winding contributions.

The scalar stationary value divided by \(g^2\), determinant (7)
and fine Pfaffian contribute to the scalar tests. The entire retained
quadratic in (11), including every curvature and momentum coefficient,
contributes to the six mass and forty derivative tests and the full
quadratic remainder. Physical source terms (12) and (26) are kept in
their own source coefficients; extracting a source-free coefficient
does not remove them from the generating function.

All matrix/source identities above are holomorphic on
\(|m|\le1/2592\). With \(R_m=1/5184\), any complete transported
mark already controlled on that disk has \(n\)-th mass derivative
at zero bounded by its uniform bound times \(n!R_m^{-n}\).
For an admitted common-reference component, the existing primitive
derivative theorem multiplies (20) by \(32\sigma A_f/u_0\);
the actual six mass tests each add their factor \(1/2\).
This last statement requires the full stationary substitution (22)
to have been paid, and all other input conditions. It does not
prove them by source translation.

The independent scalar calculation in the adjacent continuation
changes the actual mean after a generated scalar compensation.
Equations (1)–(28) then have to use that new complete physical mean.
No assertion identifies it with the canonical reference mean.

The exact finite replay is
\( \texttt{python3 -I -B verify_curved_source_transport.py} \).
It checks the universal complete source/contact algebra, the
Gaussian nilpotent shift and the rational axial first coefficient.
It does not prove a terminal Ward condition or a multiscale trajectory.
