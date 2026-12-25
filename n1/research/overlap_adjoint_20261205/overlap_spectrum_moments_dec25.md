# The mixed local matrix on the fitted sea and in the retained variation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and C14.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [local (1)](overlap_spectrum_local_dec25.md)
through **01d6967b9e2fe5f3b785fc31c8a5dee7e65f7ffb**
and the [joint vector measure](overlap_division_fourier_dec25.md),
blob **09baae0e88e4283b77593fab9511b444aa374ec3**.
Here $y=x_N$, $\beta=\beta_{\rm bare}$,
$t=\lfloor(\log_L\log y)/8\rfloor$ and
$d\rho_t=v_t^{\rm hist}\,d\mu/\mathcal Z$ as there.
The original vacuum probability is the empty
coordinate. The mass of the variation $|\rho_t|$
is bounded by $K_t'=\exp(C(1+x_t+w_0)V_t)$.
In [Fourier (2)](overlap_division_fourier_dec25.md)
one may require **any fixed finite product**
of the indicated volume factors to be at most
$y^{1/1000}$ by the same proof with a larger onset.
All the following comparisons use a single choice
of onsets with this property. In particular
$\beta/\log n$ stays in a compact positive
interval, $n=d/a$, by [trajectory (8)–(9)](overlap_occupied_trajectory_dec24.md),
blob **861e6c03a5bd8857304e336f339076d1115f7b58**.

## 1. Concentration in the variation of the same history

For every scalar gauge singlet $H_v$ on a fixed
finite stencil, Borel with value bounded by a
fixed polynomial in $1+y$, use
$$
    Y_0=a^4\sum_{\substack{v\\\mathrm{fine\ sites}}}
                     b_v H_v,\qquad m=\mathbb E_0Y_0,
                  \qquad |b_v|\le1 .
$$
In this note $m$ denotes a mean. The mass is
zero. Deterministic $b_v$ can be arbitrary.
Then, after delay,
$$
       \int |Y_0-m|^2\,d|\rho_t|\le C a^{5/2}.                       \tag{1}
$$
For the proof take two commuting labels of square
zero, one for $Y_0$ and one for its conjugate.
Allow their separate linear and mixed coefficients
in the integration stopped at $t$. In the
per-anchor norms of local (2) the degree $p=1,2$
increment and newly extracted scalar cost
$$
        Q^{2p-1}a^{4p}L^{6pr/5},\qquad Q=C(1+y)^C
$$
after $1\le r\le N-t$ steps. Use local (1)
on the first step. At later steps use
$C L\le L^{6/5}/2$ on the even directions
and the spare $Q$ in degree two for the
product of two degree-one terms, just as
in local §2. The total degree-two scalar
therefore costs at most
$$
        Q^3 d^4 a^4/(L^{8/5}-1).
$$
The total linear scalar has bound
$C Q d^4$. At the stop, summing each
remaining increment over all anchors costs
at most $Q^{2p-1}d^{4p} L^{-14p(N-t)/5}$,
using $V_t\le V_t^p$.

Use [the normalized density bound (4)](overlap_division_target_dec24.md)
and the absolute exponent and packing estimate
of [first boxes §1](overlap_division_small_dec24.md).
Testing first by the empty coordinate, the
difference between each stopped linear scalar
and its original vacuum mean is at most
$C K_t' Q d^4 L^{-14(N-t)/5}$. Indeed the remaining
terms at that degree have a single marked
increment. The empty coordinate is unchanged
by any later substitution. Multiply the
two-label expression by the exponential of
the negative vacuum means with their variables.
At mixed degree the total scalar cost now
uses the degree-two bound above and the
product of the two linear differences.
All nonscalar products at this degree have
at least one stopped increment. Pair with
the complete-line row of
[variation (2)](overlap_division_variation_dec24.md),
blob **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
Its norm $2^{3V_t}$ is included in an
increased $K_t'$. The resulting coefficient
is **exactly** the left side of (1), since
the common linear reading gives the norm
of the unintegrated ket. The upper bound is
$$
        C (K_t')^3 (1+d+y)^C
                  (a^4+L^{-14(N-t)/5}) .
$$
This proves (1) since $L^{t}\le(\log y)^{1/8}$
and $a^{-1}=n_0L^N$. In particular we have
not used positivity of the individual
packing coefficients or assumed that the
vacuum gauge law dominates $|\rho_t|$.

## 2. The numerical means

Use the following same-site adjoint columns.

* For the six increasing planes take $Y=F/g$
  and $P=(YY^T)^{-1/2}Y$ with the rank convention
  of [the clover test](overlap_clover_target_dec23.md).
* For [the spatial test §2](overlap_slice_target_dec23.md)
  take the three ordered frame columns of the two
  negative spatial faces and the first scaled
  face itself, in that order. The scale on
  $\boldsymbol q$ in that test is $\sqrt\beta$.

All pairings use the supplied Euclidean metrics.
To specify their **joint** numerical matrix,
use three independent copies of the centered
Gaussian on oriented faces with covariance the
orthogonal projection onto the closure of
lattice curls on the infinite grid. This means
the finite marginals given by that covariance.
For a forward plaquette the Fourier curl row
on bond components $i$ is
$$
         (e^{\mathrm i k_\mu}-1)\delta_{\nu i}
                 -(e^{\mathrm i k_\nu}-1)\delta_{\mu i}.
$$
For the negative pair of directions translate
this face by $-\hat\mu-\hat\nu$ with its same
orientation. For a clover average the four
translates as in [the clover multiplier (1)](overlap_edge_clovers_dec23.md).
Take the polar and frame functions on **these
same** Gaussian columns. Denote the mean dot
product of any two resulting columns by $G_{ij}$,
where $i,j$ label the chosen readings. This
specifies also the frame against a clover.
For the two clover types on planes $p,q$ it is
the plane metric times
$$
 \begin{pmatrix}
  3\kappa &\mathbb E_{\rm G}\operatorname{tr}\sqrt{YY^T}/6\\
  \mathbb E_{\rm G}\operatorname{tr}\sqrt{YY^T}/6&1/2
 \end{pmatrix},\qquad
 \kappa=\int_{[-\pi,\pi]^4}
       \cos^2(k_\mu/2)\cos^2(k_\nu/2)
       \frac{u_\mu+u_\nu}{\sum_{\rho\ {\rm axes}} u_\rho}
              \frac{d^4k}{(2\pi)^4},\qquad
 u_\rho=4\sin^2(k_\rho/2)
$$
on $p=\mu\nu$. At the isolated zero assign
the quotient zero. Indeed the only nonzero
one-site clover covariances pair the same plane
and same color, by the Fourier formula and
oddness on an unshared axis. On the resulting
eighteen independent real Gaussians of variance
$\kappa>0$, use right orthogonal invariance
and the three traces $|Y|^2$,
$\operatorname{tr}\sqrt{YY^T}$ and $3$.
The determinant is strictly positive since
$Y=cP$ with deterministic $c$ would give
zero variance for $|Y|^2$ instead of $36\kappa^2$.
For the four spatial columns it is
$$
       \begin{pmatrix}
       1&0&0&2/\sqrt\pi\\
       0&1&0&0\\
       0&0&1&0\\
       2/\sqrt\pi&0&0&3/2
       \end{pmatrix}
$$
by the one-face color variance $1/2$ and the
radial density $4r^2 e^{-r^2}/\sqrt\pi$.

For the actual local columns $h_{i,v}$,
uniformly at every fine site,
$$
          |\mathbb E_0(h_{i,v}\cdot h_{j,v})-G_{ij}|
                              \le C\beta^{-1/60}.                  \tag{2}
$$
We give the transfer, since the earlier fitted
window in the clover test is different.
Translation of a spin seam is a diagonal sign
change, so it suffices to prove (2) for the
average over all $n^4$ sites. Put
$\delta=\beta^{-1/60}$, $B=\lfloor\beta^{1/12}\rfloor$
and $\ell_\beta=1+\log\beta$. Use the pure
chart of [the two faces §§2–4](overlap_slice_gaussian_dec23.md),
blob **c920957dcf576c378a5e22941f9d35d52ec70686**,
and the **pure** clover calculation of
[the six planes §§1–3](../november_majorana_transfer_20261201/wilson_clover_planes_dec23.md),
blob **4680a29d74770166edeb177ccaf229aaaa8f5302**.
No fermion estimate of another regulator is used.

Partition the torus into boxes with sides between
$B$ and $2B$. One may first drop the faces at
the torus cut for an upper bound after shifting
each gauge factor to have maximum one. The
price in the log of the normalization for using
the open cube is at most $C(1+\beta)n^3$
by the pure comparison in [boxes (3)](overlap_massless_boxes_dec23.md).
For this use one may cut into $2^4$ congruent
half-side tiles, apply the even reflection
argument there and work with their independent
open laws. To include any omitted crossing
face squares retain half of their action
in the upper bound before dropping them.
The open chart comparison on the tiles costs
$C n^4\ell_\beta/B$ in the log. Its unshifted
small coordinates have the common Haar
and Wilson normalization of the pure laws.
The argument of the two faces (3) gives
coordinate errors at most $C/B$ in the scaled
linear faces and clovers on good interiors.
Indeed $2/g=\sqrt\beta$. Use the intersection
of the interiors. The omitted sites and bad
boxes, including their squared scaled linear
columns, contribute at most $C\delta^2$
to the normalized sum except on a set of
pure probability at most $e^{-c n^4\delta^4}$.
This uses the bad-box and crossing action
tilts and the good omitted Gaussian square
bound of the two faces §2, with the bounded
multiplicities of the six clovers. Bounded
frame and polar columns use the same count.

For completeness consider a mixed product between
the two lists. On the good-box Gaussian array
apply the two rank cutoffs of the cited estimates,
linear between $\delta$ and $2\delta$ in the
respective least singular value. Clamp linear
columns at $R=C_1\sqrt{\ell_\beta}$ by radial
projection. Their averaged product is Lipschitz
with constant at most $C R^2/(\delta n^2)$
as a function of independent standard normals.
This follows from the $C/\delta$ bounds on
the two cutoffs, the finite incidence norm
of the linear columns and the normalized sum.
For a selected set of good boxes the same
bound holds on that subset with the original
normalization. Gaussian concentration about
its own mean at excess $\delta$ costs at most
$2\exp(-c n^4\delta^4/R^4)$. The mask of bad
boxes can be summed as in the two faces §2:
the log cost including the choice of subset
is at most $C n^4\ell_\beta/B$, which divided
by $n^4\delta^4/R^4$ tends to zero.
The actual linearization error in a clamped
product is at most $C R^2/(B\delta)$.
For removal of the rank cutoffs use the
normalized counting norm of the two
small-singular-value indicators on the good
interiors. Their bounds are $C\delta$ by
the two faces (4) and the six planes (3)
with the ramp and concentration proofs there.
The excess beyond the linear clamps costs
$C\delta$ in the same norm, by the same
Gaussian tail estimates. All unclamped
column norms in this normalization are
bounded. Cauchy–Schwarz thus costs only
$C\delta$ for removing the cutoffs, including
in the Gaussian means.

Here is also a common comparison of the
means, without an independence assumption
between the two arrays. Couple the open-box
and periodic Gaussian curls on a tile by
applying both projections to the same
standard normals on faces. The difference
of the projections has rank at most
$C n^4/B$ by the common-range argument in
the two faces §4, and operator norm at most
two. The precision factor changes the
root mean square by at most $C/B$.
On the common interiors the joint face
and leaf map has bounded norm. Thus the
normalized mean square change is at most
$C/B$. A clamped product costs at most
$C R^2/(\delta\sqrt B)$ in mean, at most
$C'\delta$ since $1/24-1/60>1/60$.
The one-site periodic joint covariance
differs from the infinite one entrywise
by at most $C/n$ by summing the Fourier
oscillations in the six planes (4), with
the same $C/|k|$ derivative for the extra
translated face rows. The two square roots
therefore differ in norm by at most
$C/\sqrt n$, also at a singular covariance.
Indeed the two positive matrices bound
each other up to $C/n$ times identity, so
operator monotonicity of square root gives
the two ordered inequalities. This last
coupling costs at most $C R^2/(\delta\sqrt n)$.
For a good subset use the same full norm
bounds and restrict the final sum. The
omitted fraction of the limiting mean is
at most $C(\delta^2+B^{-1})$ on the event
above.

Finally [corner pressure (1)](overlap_corner_pressure_dec19.md),
blob **c803fd944a22911d4191ad468db5e5b9b25425d4**,
gives for the full zero-mass density relative
to pure gauge a log second moment at most
$C n^4\ell_\beta^{33}\beta^{-3/2}$. Its
hypothesis is the compact logarithmic interval,
which was checked at the start. This moment
cost divided by $n^4\delta^4/R^4$ tends to zero.
By Cauchy–Schwarz, the exceptional probability
under the original law is at most
$C\exp(-c' n^4\delta^4/R^4)$.
A product is bounded everywhere by $C\beta$.
This proves (2).

## 3. Contacts

For deterministic scalar weights $|b_v|\le1$
supported in a fixed compact physical region,
(1), (2) and Cauchy–Schwarz give
$$
 \int\left|a^4\sum_{\substack{v\\\mathrm{sites}}}
          b_v(h_{i,v}\cdot h_{j,v}-G_{ij})\right|d|\rho_t|
        \le C_B\big((K_t')^{1/2}a^{5/4}
                         +K_t'\beta^{-1/60}\big).                  \tag{3}
$$
Here the subscript on $C_B$ denotes the physical
region. For Lipschitz spin profiles the product
weight is $f_i(av)^T C^{-1} f_j(av)$ after
rescaling by its deterministic bound. Replacing
the sum of that weight times $a^4$ by the
physical integral costs $C_B a$ before the
volume price. In particular we may take this
contact simultaneously with a bounded linear
observation of the retained ket at its
allowed volume cost, by increasing the fixed
product in the onset. The matrix is calibrated
in the original sea, including its massless
denominator.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
