# The complete free mass chart and a uniform complex mass disk

24 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, mass/extraction agent. Task: Issue 72; immutable input
and route are recorded in [work_packet.md](work_packet.md).

This is a complete-reference theorem. It supplies a complex mass domain
for the actual repeated free operator, its covariant path extension, and
the lifted fine Majorana integration. It does not identify the physical
interacting critical mass. Every alias, winding, scalar Pfaffian, original
source contact and higher interaction degree is retained.

The zero-mass input is
[free_blocked_fermion_family.md](../../stage35_20261124/sources/free_blocked_fermion_family.md),
equations (2)--(23). The exact real mass transport is already recorded in
Issue 69 / PR 73, head
`666f5a0dbfa2b79e97d8958f76fa791bce7504b5`,
`n1/research/critical_closure_20261125/mass/critical_mass_precision.md`.
The new statement here is the full operator's joint mass/momentum
analyticity and its complete coefficient and source interface.

## 1. Use the full free family as the mass coordinate

Keep the original Wilson symbol, complete alias weights, and contact
coefficient of the cited free-family note. For a blocking factor
\(b=3^j\), parameterize the original Wilson mass by
\[
 \mu_b(m)=\frac{m}{b-(b-1)m/2},\qquad
 c_b=\frac{1-b^{-1}}2.
 \tag{1}
\]
Here \(m\) is the zero-momentum mass of the infinite-cover free symbol.
The exact covariance, initially away from its physical poles, is
\[
 G_b(p;m)=c_b+\frac1b\sum_{\ell}w_b(p,\ell)
 \left[D_W\!\left(\frac{p+2\pi\ell}{b}\right)
                                      +\mu_b(m)\right]^{-1}.
 \tag{2}
\]
The sum contains all \(b^4\) aliases. For \(b=1\), (2) gives exactly
\(D_1(p;m)=D_W(p)+m\). At zero momentum only the zero alias has
nonzero weight, and the full continuation constructed below obeys
\[
                         D_b(0;m)=m\,\mathbf 1.
 \tag{3}
\]
Indeed \(G_b(0;m)=c_b+[b\mu_b(m)]^{-1}=m^{-1}\) where
the displayed inverses exist, and the resulting operator identity
extends analytically through \(m=0\).

For \(L=3^k\) define the exact next mass by the already known map
\[
 m'=\frac{Lm}{1+(L-1)m/2}.
 \tag{4}
\]
Direct substitution, without a series truncation, gives
\[
 \mu_{bL}(m')=\mu_b(m),\qquad
 c_{bL}=c_L+L^{-1}c_b.
 \tag{5}
\]
The complete box-average composition of the cited note, (3a), then
proves the full matrix identity
\[
 D_{bL}(p;m')^{-1}
     =c_L+L^{-1}Q_LD_b(m)^{-1}Q_L^\dagger.
 \tag{6}
\]
Equations (5)--(6) concern the entire free operator; the zero-momentum
formula alone would not imply them. The scalar Gaussian factor and
the source terms are recorded explicitly in Section 5.

## 2. A fixed disk independent of depth and volume

Keep the momentum constants of the zero-mass theorem and choose
\[
 \delta=\frac1{2^{18}\pi^2},\qquad
 \sigma=\frac1{2^{21}\pi^2},\qquad
 r_m=\frac1{2^{20}\pi^2}.
 \tag{7}
\]
For \(|m|\le r_m\), (1) gives
\[
                     |\mu_b(m)|\le2|m|/b.
 \tag{8}
\]
All the following inequalities hold for complex mass and complex
momentum with \(\|\operatorname{Im}p\|_1<\delta\).

First suppose \(\|\operatorname{Re}p\|_1\ge1/16\). The zero-mass
proof gives \(32\pi b\) for every complex original Wilson inverse.
The additional mass perturbation has Neumann parameter at most
\(64\pi r_m<1/2\); the perturbed inverse is at most \(64\pi b\).
The exact resolvent identity and the complete weight sum, at most two,
therefore give
\[
 \begin{split}
 \|G_b(p;m)-G_b(p;0)\|
 &\le b^{-1}\,2\,(32\pi b)\,(2|m|/b)\,(64\pi b)\\
 &=8192\pi^2|m|\le\frac1{128}.
 \end{split}
 \tag{9}
\]
For \(b\ge3\), the zero-mass covariance has least singular value
\(29/96\). Thus the massive covariance in this region is invertible
with least singular value at least \(113/384\), and
\(\|D_b(p;m)\|\le384/113<4\).

Next suppose \(\|\operatorname{Re}p\|_1<1/16\). Then
\(\|p\|_1<1/8\). Keep the complete sum over nonzero aliases and
the contact in \(E_b(p;m)\), and set
\[
                  A_b(p;m)=b[D_W(p/b)+\mu_b(m)].
\]
The earlier nonzero-alias inverse bound \(b\), followed by the
mass Neumann estimate, gives
\[
 \|E_b\|\le\frac12+\frac{e^{1/8}}{1-2r_m}
            \le\frac12+\frac{512}{441}<2,
 \qquad
 \|A_b\|\le\frac3{23}+2r_m\le\frac3{23}+\frac1{64}.
 \tag{10}
\]
The exact averaging weight satisfies \(|w_b(p,0)-1|\le1/7\).
Consequently
\[
 \|w_b(p,0)+A_bE_b-1\|
       \le\frac{65}{161}+\frac1{32}<\frac12.
 \tag{11}
\]
Use the ordered full-matrix factorization
\[
              D_b(p;m)=[w_b(p,0)+A_bE_b]^{-1}A_b.
 \tag{12}
\]
It agrees with (2) wherever the physical inverses in (2) exist.
Equation (11) makes (12) holomorphic through every moving physical
zero of \(A_b\), and gives norm less than one in this region.
No inverse on a physical zero mode is required. Relabeling the full
alias list gives the original momentum periodicity; the two local
formulas agree on their common domain.

For \(b=1\), the original Wilson symbol is entire. Its real norm
is at most eight, and its imaginary change is at most \(2\delta\).
Adding \(|m|\le r_m\) gives norm less than nine. We have proved
\[
 \boxed{\begin{gathered}
 D_b(p;m)\text{ is jointly holomorphic for }
 |m|<r_m,\quad\|\operatorname{Im}p\|_1<\delta,\\
 \|D_b(p;m)\|<4\quad(b\ge3),\qquad
 \|D_b(p;m)\|<9\quad(b\ge1).
 \end{gathered}}
 \tag{13}
\]

## 3. Complete coefficients, winding terms and covariant compensation

Denote the coefficient of \(m^n\) in the complete kernel block at
cover displacement \(r\) by \([m^n]D_b(r;m)\). Cauchy's formula
in the mass disk and the four Fourier contour shifts by
\(\pm i\sigma\) give
\[
        \|[m^n]D_b(r;m)\|
          \le9r_m^{-n}e^{-\sigma|r|_1}.
 \tag{14}
\]
The full four-spinor and three-color block is meant in (14).
Periodize the entire kernel with the original thermal signs and
allowed flat holonomies. The same cover sums bound its weighted
rows and columns on every compatible finite volume.

The parameter in (3) is a cover-symbol coordinate. On an actual
thermal torus, the shortest-lift interpolant used by C13 can differ
at zero momentum from (3): zero is not an allowed thermal momentum.
All winding terms are retained in that interpolant and its exact
remainder. If the smallest period is \(L_{\min}\), their difference
has the explicit block bound
\[
 18e^{-\sigma L_{\min}/4}S_0(e^{-\sigma/2}),\qquad
 S_0(q)=\left(\frac{1+q}{1-q}\right)^4.
 \tag{15}
\]
To prove (15), a changed shortest lift has an original displacement
of length at least \(L_{\min}/2\); the two possible Fourier factors
cost at most two, and half the decay in (14) sums the remaining cover
displacements. Thus this note does not set a finite-volume mass
artifact to zero.

Covariantize every kernel block by the existing average over all
twenty-four coordinate-order paths. Let \(D_b^{\rm cov}(U;m)\)
be this full path operator, with the same winding convention.
For a complete mass Taylor radius \(r<r_m\), put \(x=r/r_m\).
If the current-link component radius is at most \(\sigma/12\)
and the support exponent is at most \(a\le\sigma/4\), (14) gives
the following complete scalar coefficient bound at fine-fermion
radius \(h\):
\[
 \boxed{
 \left\|\frac12\lambda^TC
 [D_b^{\rm cov}(U;m)-D_b^{\rm cov}(U;0)]\lambda
       \right\|_{h,r,\mathrm{root},a}
 \le648h^2e^a\frac{x}{1-x}
             [S_0(e^{-\sigma/2})+S_1(e^{-\sigma/2})].}
 \tag{16}
\]
Here \(S_1(q)=\sum_{r\in\mathbb Z^4}|r|_1q^{|r|_1}\), the
same lattice moment as in the curved-reference proof. Its explicit
value is \(8q(1+q)^3/(1-q)^5\). The factor 648 is
\(144\cdot9/2\), a conservative conversion from the full matrix
block to its complete quadratic coefficients. A root in a translated
path has at most \(|r|_1+1\) choices. Its gauge Taylor majorant is
\(e^{3\rho|r|_1}\), and its support weight is
\(e^{a(|r|_1+1)}\). These costs leave at least half of the decay
in (14). The twenty-four paths are averaged, not added with unit
weights. All separate coefficient suprema are taken before summing.

The existing guarded composition theorem applies to these same path
atoms after its auxiliary-slot and support-margin choices. Its
actual factor \(C_{\rm guard}\) multiplies the right side of (16);
all guards and all absolute stationary-mean coefficients, including
their constant parts, are then included in the support. This use
requires the already stated small absolute mean and its full
coefficient bound; a real center alone is not a substitute.

Changing from the reference \(D_b^{\rm cov}(0)\) to the chart in
(16) is the exact identity
\[
 \begin{split}
 e^{-\lambda^TC D_b^{\rm cov}(0)\lambda/2+V}
  =e^{-\lambda^TC D_b^{\rm cov}(m)\lambda/2}
   e^{V+\lambda^TC[D_b^{\rm cov}(m)-D_b^{\rm cov}(0)]\lambda/2}.
 \end{split}
 \tag{17}
\]
If the previous split instead used \(D_b^{\rm cov}(0)+mI\), replace
the difference in the last exponent by
\(D_b^{\rm cov}(m)-D_b^{\rm cov}(0)-mI\). Its additional complete
norm is at most \(6rh^2e^a\). For \(b=1\) this last difference
vanishes identically. At later depths it is a full local kernel;
keeping only its zero-momentum value would lose the free kinetic
and higher-derivative response. No such loss occurs in (17).

## 4. An all-compact lifted reference on a complex mass disk

Use the exact positive curvature potential and constants
\(M_f,\rho,H,\beta\) of
[global_stabilized_majorana_reference.md](../../stage40_connected_20261124/extraction/global_stabilized_majorana_reference.md),
with its optional on-site mass set to zero. Its complex fine matrix
has real part at least \(1/(4M_f)\). Replace only its covariant
free term by \(D_b^{\rm cov}(U;m)\), keeping the same curvature
potential and complete forest lift. Define
\[
 K_D=9S_0(e^{-\sigma/2}),\qquad
 r_{\rm lifted}=\frac{r_m}{1+16M_fK_D}.
 \tag{18}
\]
At \(|m|\le r_{\rm lifted}\), (14) and the complete transport
majorants give operator row and column perturbation at most
\(K_Dx/(1-x)\le1/(16M_f)\). The full matrix consequently obeys
\[
 \boxed{\operatorname{Re}L_b^+(U;m)\ge\frac1{8M_f},\qquad
                   \|L_b^+(U;m)^{-1}\|\le8M_f.}
 \tag{19}
\]
This estimate holds on the entire original compact gauge cycle and
its stated complex link neighborhood, uniformly in depth and volume.
It is a conditional fine gap, not a physical mass gap. The opposite
curvature term and the exact compensation (17) remain in the complete
interaction.

The complete scalar-entry word budget of that reference may be
increased from \(H\) to \(H+9/M_f\): at its support exponent
the mass difference costs at most \(144/(16M_f)\). Thus (19)
and this explicit budget verify the inputs of the original
finite-support inverse and logarithm construction, including its
strong coefficientwise compact envelopes. Use the mass radius
\(r_{\rm lifted}/2\) for its output and reserve the larger disk
in (18). A fixed matrix block's extra mass Cauchy sum costs at most
two. This is one commuting parameter, independent of box size and
volume; it does not change the geometric inverse-power convergence.
All its finite cutoff, support and source constants can therefore
be selected by the same displayed formulas with
\(c=1/(8M_f)\), \(H\) increased by \(9/M_f\), and that factor two.

For real mass, the full charge skewness and Majorana reality continue
to hold. The complete homotopy from the identity to \(L_b^+(U;m)\)
stays accretive. It fixes the scalar Pfaffian ratio as positive on
the real compact cycle and its analytic logarithm on the complex
domain. This assertion concerns only the lifted reference Pfaffian.

## 5. Full Gaussian source identity and a fixed grouped fine disk

For the exact grouped free block, let
\[
 K=D_b(m)+\frac2{L-1}Q_L^\dagger Q_L,
 \qquad m'=\frac{Lm}{1+(L-1)m/2}.
\]
Here \(K\) names the complete conditional matrix in this paragraph;
it is not a physical inverse or a retained-field restriction. The
full source completion, with the pinned left-placed odd sources, is
\[
 \begin{split}
 &\int d_C\lambda\,c_L^{6V_c}
 e^{-(\chi-L^{-1/2}Q_L\lambda)^TC
                 (\chi-L^{-1/2}Q_L\lambda)/(2c_L)}
 e^{-\lambda^TC D_b(m)\lambda/2+\eta^TF\lambda+V(\lambda)}\\
 &=c_L^{6V_c}\frac{\operatorname{Pf}(CK)}{\operatorname{Pf}C}
 e^{-\chi^TC D_{bL}(m')\chi/2
       +\frac{2\sqrt L}{L-1}\eta^TFK^{-1}Q_L^\dagger\chi
       -\frac12\eta^TFK^{-1}C^{-1}F^T\eta}\\
 &\quad\times\int d\mu_{K^{-1}C^{-1}}(\xi)\,
 \exp V\left(\xi+\frac{2\sqrt L}{L-1}K^{-1}Q_L^\dagger\chi
                                      -K^{-1}C^{-1}F^T\eta\right).
 \end{split}
 \tag{20}
\]
The last measure is the complete normalized conditional Majorana
Gaussian with the displayed covariance. Every coefficient of the
interaction exponential is retained. In particular both source terms,
the scalar Pfaffian, and the source-dependent shift of the entire
interaction are part of the chart. A free mass derivative creates no
interaction remainder when all of these reference factors are moved
together using (5)--(6).

For an explicit free fine disk, use the improved proved zero-mass grouped
bound \(M_L=327L\) in
[grouped_covariance_and_original_sources.md](../sources/grouped_covariance_and_original_sources.md),
equation (10), independently checked in
[grouped_covariance_sources_review.md](grouped_covariance_sources_review.md).
This replaces the older sufficient value \(27\pi^2L(L-1)/4\).
Cauchy's estimate from (13), at fixed
real momentum, gives
\[
       \|D_b(m)-D_b(0)\|\le\frac{4|m|}{r_m-|m|}
 \tag{21}
\]
for \(b\ge3\); the same larger right side bounds the exact
\(|m|\) change for \(b=1\). If
\[
 |m|\le\min\left\{\frac{r_m}{2L},
                        \frac{r_m}{1+8M_L}\right\},
 \tag{22}
\]
then \(|m'|<r_m\), the perturbation in (21) is at most
\(1/(2M_L)\), and \(\|K^{-1}\|\le2M_L\). The first restriction
uses \(|1+(L-1)m/2|\ge3/4\). Every finite compatible thermal
volume and every flat unitary holonomy is included by periodization.
The radius is independent of the starting depth and volume for a
fixed grouping factor. The stronger original-Wilson value \(158L\)
can be used when \(b=1\), but is not imposed on all later members.

## 6. What this removes, and what remains

Equations (13)--(22) give an actual complete complex-mass reference
domain, not merely a zero-momentum Taylor calculation. They remove
the artificial order-one free mass-to-remainder response caused by
using \(D_b(0)+mI\) as the entire free family. They provide positive
mass radii for Cauchy bounds on complete interacting maps that are
proved to belong to the corresponding input class.

They do not prove that an actual accumulated interaction belongs to
that complex-mass class, that its mass derivative is small, or that a
physical Ward numerator is transverse to the mass coordinate. The
finite-volume artifacts in (15), every higher fermion term, and all
original source contacts must remain in the coupled tuning problem.
No B08 completion or trajectory is claimed by this reference theorem.
