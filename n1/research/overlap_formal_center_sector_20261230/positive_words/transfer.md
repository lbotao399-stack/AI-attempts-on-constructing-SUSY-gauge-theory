# Which external ensembles can use the occupied estimates?

Throughout, A and F are the fixed main directories in [README](README.md).
In A, `occupied_X` denotes `overlap_occupied_X_dec24.md`, `division_X`
denotes `overlap_division_X_dec24.md`. This is a conditional comparison
at the level of the multiscale inputs. The local hypotheses below are
essential. The finite results [S1–S3](susceptibility.md) and the
[large orders](tail.md) are independent of this comparison.

## 1. Exact change of charts

Let $b$ be the alternating four by four matrix of the periods, over
$\mathbb F_2$. For $b\ne0$ with $h=0$, it has rank two. In fact its
determinant is $h^2$. Choose $b_{ij}=1$. Its columns $i,j$ form a
basis, so comparison on rows $i,j$ gives
$b=u v^T+v u^T$ with $u,v$ those columns. The space
$E=\langle u,v\rangle$ is intrinsic. Conversely the wedge is the same
for every ordered basis of a given plane. Put
$$
 I=-\mathrm i\sigma_1,\quad J_c=-\mathrm i\sigma_2,\quad
 \Omega_\mu=I^{u_\mu}J_c^{v_\mu},\qquad
 \Omega_\mu\Omega_\nu=(-1)^{b_{\mu\nu}}\Omega_\nu\Omega_\mu .
$$
Use $U$ on the cover with transition $\operatorname{Int}\Omega_\mu$
and spinor transition $-\operatorname{Ad}\Omega_\mu$. For $b=0$ use
all $\Omega=1$. At a site of a chosen period use the periodic variable
$U'_\mu(x)=U_\mu(x)\Omega_\mu^{w_\mu(x)}$, with $w$ the outgoing wrap
indicator. On a positive face put $A_1=\Omega_\mu^{w_\mu(x)}$,
$A_2=\Omega_\nu^{w_\nu(x)}$, and let $U_1,U_2,U_3,U_4$ be its four
forward links (directions $\mu,\nu,\mu,\nu$), evaluated in the period.
The represented product is
$$
 U_1 A_1 U_2 A_2 A_1^{-1} U_3^{-1} A_2^{-1} U_4^{-1}.
$$
Commuting $A_2$ past $A_1^{-1}$ yields the cover product
$U_1(A_1 U_2 A_1^{-1})(A_2 U_3 A_2^{-1})^{-1}U_4^{-1}$
times $(-1)^{b_{\mu\nu}w_\mu w_\nu}$. This is precisely the sign
removed in F/anchors. Inverse faces follow by inversion and changing
base point. Right invariance of Haar applies on each independent link.
The signed adjoint hops in $U'$ implement the claimed transitions,
including both hops incident to a seam. Thus the entire Wilson matrix,
its half-overlap and all centered words are the prescribed ones.
Spin frames and adjoint frames have positive determinant on the
full Majorana coordinates. Source transport carries the rows and their
partners along with the fields. Cohomologous $B$ use F/anchors 13–25,
including pullback of every spectator. Nothing identifies integrals
in distinct classes.

On the three color axes the adjoint characters are $v,u,u+v$.
The effective free-fermion characters add $\mathbf a=(1,1,1,1)$.
Define
$$
 {\cal G}=\{0\}\ \cup\
   \{ b\ne0:\ h=0,\ \mathbf a\notin\operatorname{im} b\}.
$$
There are $15\cdot14/6=35$ planes, $14/2=7$ through $\mathbf a$.
Thus **28 nonzero classes** have a free gap of order $1/n$ or larger
for every color on a box of side $n$. Seven other rank-two classes
have a periodic color in the flat background. With an anticommuting
pair in $SU(2)$ both elements must have trace zero (each is conjugate
to its negative). Their unit imaginary quaternion axes are perpendicular.
Any further holonomy commuting or anticommuting with both is in
$\{\pm1,\pm I,\pm J_c,\pm I J_c\}$ in that basis, by the simultaneous
eigenspaces of conjugation. Hence a flat choice cannot realize rank four,
or remedy those seven characters. A periodic color gives a zero momentum
of the free $D$, and by the same free projection formula rules out
the first-box inverse at the flat point. This says nothing about a
lower bound using a different neighborhood.

The A09 index and occupied_bands (6) give charge zero mod four for every
admitted field and repaired reference of these rank-at-most-two classes.
Apply A09 with the corrected physical cap and the four-sign transfer
of F/anchors at the Wilson end $P_1$. Use the rank homotopy to a
general band only on the smaller repaired collar $\eta_0$.
It uses adjoint plaquette norms, preserved by the lift. Charge is a congruence. Extra
chiral kernel lines are retained. For rank four this argument gives
two modulo four at the microscopic end. The vacuum compensation and
neutral unmarked argument below are unavailable there.

## 2. Local hypotheses for the conditional estimate

A/overlap_vacuum_energy_zero_dec26.md §1 Lemma 1(a,b) gives the model
comparison for a single plane and periodic spin. Its final limitations
explicitly flag transfer of the packets. We detail both the needed
assumptions and the argument for arbitrary rank two with four AP cuts.
We use neither its fixed-label comparison for arbitrarily many labels
nor its comparison of normalized expectation values. In particular
the following are **inputs**, not consequences of F/pressure.

* **H0.** Use the fitted A trajectory, its analytic band, raw
  unconditioned gauge transition and AP comparison in
  A/overlap_antiperiodic_hierarchy_dec25.md §§1–3, including
  occupied_trajectory, division_small and division_periods with a
  common choice of all auxiliary rules. Keep the bounds on the A
  arrays and unmarked scalars and the cited November integration
  hypotheses. The repaired compatible column must be used consistently
  in both descriptions of each shared step.
* **H1.** Assume the occupied one-step expansion and estimates on the
  recorded supports, also with the above isometric deck transports.
  Specifically use occupied_startup, occupied_integrand and
  occupied_components §1 for the size domain $16w$, support and
  exceptional estimates including differences on assigned sets,
  occupied_generated and occupied_inherited for the short-zero
  input with spare output exponent and the linear principal estimate
  without short zeros (inherited (3)), and occupied_stationary §5,
  occupied_bands and occupied_curvature for summable lifted kernels,
  variation and the common free strip. The required comparison on
  an A input is the following local version. After identifying short
  entries by a common lift, terms requiring a winding or box-scale
  support have combined bound $Cw_s$ **with a fixed spare exponential
  in the output cover count**, for both evaluations of that input.
  Long inputs are retained with their transport or estimated in
  absolute value with the corresponding input reserve. The estimate
  is after the local cancellations used in generated and inherited.
  Pure free and stationary image errors can instead have cost
  $C_L(1+x_s)^C e^{-c_L n_s}$ per root. For a difference of inputs of
  size $\epsilon$ one needs the principal bound $CL^4\epsilon$ and
  the additional-occurrence and flagged estimates below, without
  short zeros on that difference. Include the graded bounds from
  components items 2–3 at zero trial wave, the second bound of
  occupied_wave (5) throughout the input size domain, holomorphic
  variation with tests held fixed, and the fixed A mask adjustments
  and redistributions after the fitted wave. Keep the absolute bounds of
  division_small (1) on classical, stationary and graph factors and
  their weak-neighborhood bounds (3)–(4) with the corresponding
  gapped meshes when used. Include the exact normalized ket transition
  preserving the empty plus pairing. The compensation uses A throughout.
* **H2.** Assume the local mark estimates specified in
  [moments §2](moments.md) on this small unmarked domain. These
  concern anchored coefficients **before** division or final pairing,
  with no bound on the number of labels and no spectral projection.

Here $n_s$ as a running size means $n_s(i)=n_0 d L^s$ with $n_0$
on the right the reference side before multiplication by $d$, $x_s=x+s\ell$ with the drift of
occupied_trajectory, $b_s=\lceil(\log x_s)^2\rceil$,
$T_s=n_s/b_s$, $S_y=\exp((\log\log y)^2)$ and $w_s=w(x_s)=S_{x_s}/\sqrt{x_s x_{s+1}}$ of
the occupied norms. We use $w_s\asymp S_{x_s}/x_s$,
$w_t\le 2w_s$ for $t\ge s$. Take the support reserves, large
$L=3^{k_0}$, letter weight, large $C_L$ and delay in $x$ in
the order of A, with $C_L b_0\le n_0\le3C_L b_0$.
The order matters since $T_0$ may be only order $C_L$ as $x$ grows.

## 3. Locality checks and one auxiliary choice

On a contractible recorded set one can choose a common sheet, with
a gauge frame and spin sign for each vertex. This applies to the
entire connected support, including branches of decision stencils,
tag windows, guards, masks, repairs, frozen sets, tree paths and open
ends. A short support can always be taken of diameter $<n_s/4$ on
its lift, charging larger connected records to the cover reserve.
A simultaneous gauge rotation on the lift is arbitrary. Extend it on
its other copies by conjugation and arbitrarily elsewhere on a period.
The small global centralizer of the deck matrices does not restrict
local covariance. Fundamental joining paths retain their group
transports, while adjoint lifts have diagonal signs in this basis.
Free kernels computed on the lattice descend by the character in
each color. Conjugation on the gauge algebra uses the adjoint
characters alone. This is the periodization step in occupied_lifts
and occupied_stationary. A changed image after factoring the chosen
short path requires a path of length at least a fixed fraction of $n_s$.

There is a subtlety for the finite net of occupied_repair §1.
A site Haar frame transformed on successive sheets by right
multiplication by $\Omega_\mu^{-1}$ is only consistent **up to
central sign**. A general ordered net on framed fundamental bonds need
not commute with that ambiguity. Here is one sufficient choice, made
before fitting. In each cell needing a boundary fit, choose a rooted
tree of its original framed links, transported with the orientation
marks. Assign vertex signs $z_v$, root $+1$, recursively so the first
nonzero real quaternion component of each oriented tree edge
$z_v U_{vw}z_w$ is positive. Carry the frame of components with the
conjugation mark. Under vertex signs $\epsilon$ the new choices are
$z'_v=\epsilon_{\rm root}\epsilon_v z_v$, by induction. Apply the
fixed finite net to the **already assigned** boundary in this sign
frame. Undo the signs on its newly assigned bonds. Passing cells
just keep their original bonds. By dimension induction the normalized
boundary is identical for both choices of representatives, so the
result commutes with vertex signs. Central sign transport is isometric
on fits, pure-gauge differences remain pure gauge and neither the
passing rule nor the constants change. The extra reads are Borel
inside the same bounded cell windows. Now the single Haar site frame
law, with instructions shared on overlapping windows, works on all
lifts. Undoing the frames after fitting gives well-defined covariant
links on the cover. The finite dependence assertion concerns the
auxiliary law only.

This is a possible implementation of the boundary choice, not a claim
that changing an already fixed net leaves the fitted numbers invariant.
If the specific A auxiliary selection is fixed independently, one
must verify the consistent local comparison for that selection or
retain H1 explicitly. The microscopic integral at a specified bare
coupling contains no repair law. The calibrated coupling may depend
on that law.

## 4. Cost of keeping the untwisted subtractions

Use exactly the waves, gauge coefficients and scalar compensation
of A. Do not impose the A momentum or the hypercubic short-zero
equations on a twisted ensemble. Compare the two steps by adding
and subtracting evaluation on the A input in the transported charts.
This is a coefficient comparison. It does not map a typical A gauge
field to a typical field of the other ensemble. Only short lists
are identified. In particular estimates on long lists in H1 must
also cover differences in their assignments.

With that common input, all short decisions and contractions agree
except for image tails. A connected record extending across a period
or with diameter a fixed fraction of $n_s$ costs at least $cT_s$
cover units. Spend the spare exponent of H1 before summing, giving
$Cw_s e^{-2cT_s}$ after adjustment of $c$. The faster image term
in H1 fits this bound because $b_s\ge(\log x_s)^2$. It would
**not** suffice to give the former bound a prefactor $x_s^C$.
With changed input, root the multilinear difference at a changed
occurrence. The principal term with no short-zero gain costs
$CL^4$ per unit norm including all children. Here are the remaining
costs with $w=w_s$, $g=x_{s+1}^{-1/2}$ and $p$ any fixed polynomial
reserve of components §1. Vary inside the $16w$ domain at fixed tests
on a disk of radius comparable to $w$ about small inputs.
At zero trial wave, the regular terms with input $E$ beyond the
principal one are $O(pgw)$ by components item 2. At $E=0$ the
two low cumulants of item 3 are independent of the exceptional
input and the remainder is $O(pg^3)$. Hence even for changes of the
exceptional input the regular error costs $O(pg+pg^3/w)=o(1)$ per
unit norm by Cauchy. Exceptional outputs cost
$O(e^{-c_L S_{x_{s+1}}^2}/w)=o(1)$ by item 1. For the common fitted
wave $\zeta_s$ subtract the input-independent
$\zeta_s\mathcal D$ and flat terms of occupied_wave (5). Its second
estimate gives an extra $O(pg|\zeta_s|/w)=o(1)$ by Cauchy and
$h_*^2|\zeta_s|\le Cw/L$ from (6). This last comparison concerns
variation within one chart. Differences of the fixed wave terms
between charts are covered by the first comparison in H1.
Enlarge the multiplier to a fixed $K_L$ after the common
redistributions.
No cancellation is demanded of the residual short readings. In
particular any residual constant can be kept in the regular log
instead of subtracting it a second time.

At the bare level the same comparison has zero initial difference
on lifts, with the startup image costs included in the first step.
Thus the difference in the outgoing norms is bounded by
$$
  C\sum_{t\ge s} K_L^{t-s}w_t e^{-2c T_t}
          \le C' w_s e^{-cT_s}.                                      \tag{T1}
$$
Indeed $T_{s+1}\ge (L/2)T_s$, so the remaining series is geometric
or smaller for $T_0\ge C_L$ sufficiently large. Make the right side
$\le w_s/1000$. Downward induction from the A bound $w_s/1000$
gives $w_s/500$ and keeps the interpolation of inputs inside the size
domain. Scalar remainders, if collected separately, cost at most
$C\sum_s n_s^4 e^{-cT_s}\le C' n_0^4 d^4$. This proves the needed
size conclusion of Lemma 1(b) under H0–H1. In particular neither
the assertion of short zeros in occupied_reset (1) for B nor a
period-uniform normalized lower bound was assumed.

The proof does not reestablish the November local integration or
the entire packet with projective seams. In particular identifying
non-winding terms alone does not prove the spare-exponent estimate
of H1 after cancellations. That is the main unverified transfer
input. The conditional conclusions below separate this issue from
the subsequent denominator and all-order costs.
