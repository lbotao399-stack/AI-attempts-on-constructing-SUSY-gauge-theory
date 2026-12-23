# Local plaquette frames on an open overlap tile

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the physical action and four local covectors](overlap_slice_target_dec23.md)
through **8f11290851bdde0c08197e7c0feb92efb548bda4**.
Keep $\ell=1+\log\beta$ and the physical tile of $n^4$ sites.
All norms use the original spatial and color metrics or
counting measure. Here the small boxes have **four** directions.

## 1. Estimates before the fermion comparison

Use the pure open tile probability of
[boxes (4)](overlap_massless_boxes_dec23.md). Partition each of
its four intervals into intervals of lengths between
$L=\lfloor\beta^{1/12}\rfloor$ and $2L$ and take product
boxes $Q$ of $v_Q$ sites. Write $\delta=\beta^{-1/60}$.
In each $Q$ gauge fix the increasing-axis tree of
[open charts §2](../joint65_20261211/creutz_response_dec12.md),
blob **a9e8d13e15d12ecf0e5cbad2e574240345787795**.
Let $I_Q$ consist of all sites with both negative faces
internal to $Q$. It omits at most $C v_Q/L$ sites.
Use $X_x$ for the first scaled plaquette vector at $x$
in this tree frame. For $h_x$ take one of the four
covectors of the target in that same frame.
Call the box good if
$\beta E_Q\le A v_Q$ for its internal sum of fundamental
plaquette deficits and sufficiently large fixed $A$.
The events below refer only to internal links of the tile.

Except for pure open probability at most
$\exp(-c n^4\delta^4)$ all the following hold together:
$$
 \begin{aligned}
 &\sum_{Q\ {\rm bad}}(v_Q+\beta E_Q)\le C n^4\delta^2,\\
 &\sum_{Q\ {\rm good}}v_Q
    \left|\frac1{v_Q}\sum_{x\in I_Q\ {\rm sites}}h_x\right|^2
                              \le C n^4\delta^2,                    \tag{1}\\
 &\sum_{Q\ {\rm good}}\sum_{x\in I_Q\ {\rm sites}}
        (|X_x|-C_0\sqrt\ell)_+^2\le C n^4\delta^2,\\
 &\sum_{Q\ {\rm good}}v_Q
   \left|\frac1{v_Q}\sum_{x\in I_Q\ {\rm sites}}|X_x|^p-\mu_p\right|
                  \le C n^4\delta,\qquad
                \mu_1=2/\sqrt\pi,\quad \mu_2=3/2 .
 \end{aligned}
$$
Here $p=1,2$, $C_0$ is sufficiently large and $z_+=\max(z,0)$.
Also except on that probability bound,
$$
 \begin{aligned}
     \beta E_{\rm tile}&\le C n^4,\\
     \sum_{\substack{x\ {\rm omitted\ sites}\\
              \text{first face internal to tile}}}
                    |X_x|^2&\le C n^4\delta^2 .                    \tag{2}
 \end{aligned}
$$
In the second line omitted sites mean the complement of
the union of $I_Q$ over all boxes. Use the norm of the
first vector there, independent of the frame. It is
important to control crossing faces even for an observable
supported far from the tile boundary.

## 2. Gaussian comparison with a set of bad boxes

On each good box write $X_e$ for the off-tree bond logs
as in open charts (2)–(4), $B$ for the linear curl and
$G_Q$ for that Gaussian mass. In this paragraph $X_e$
is a bond variable, distinct from the face vector $X_x$.
On a good box
$$
 \max_e |X_e|\le C_A L^{5/2}/\sqrt\beta,\qquad
 \left|\sqrt\beta\,\boldsymbol q_f-\sqrt\beta(BX)_f\right|
                         \le C_A/L .                              \tag{3}
$$
The first inequality is the tree filling by at most $6L$
faces with bounded multiplicity, followed by Cauchy–Schwarz.
For the second use the four exponentials of a plaquette
with the generator convention of the target, so the
remainder is bounded by $C\sqrt\beta\max|X_e|^2$.
The good-box measure is dominated by the Gaussian
of relative precision $1-C_A/L$ times
$G_Q e^{C_Av_Q/L}$ by open charts (3). Indeed dropping
the collar quotients increases the weight. We use quotient
by the value at identity for this comparison in both
numerator and denominator. All resulting constants cancel.

The open tile partition is at least
$\prod_Q G_Q\exp(-C n^4\ell/L)$ by the boundary restriction
of open charts (4): the same restriction applies to internal
seams and there are no factors on the exterior boundary.
Tree fixing uses only internal site rotations with the
independent crossing links transformed too, preserving their
product Haar measure. On each bad box use open charts (2)
after retaining an exponential of $\beta E_Q/4$. This costs
at most $G_Q e^{-c_A v_Q}$ on that box. Thus we can sum
over all bad sets at log cost at most $C n^4/L^4$. The
extra exponential in $\sum_{\rm bad}\beta E_Q/4$ proves the
first line of (1) by Markov since $\ell/L=o(\delta^2)$.
For $E_{\rm tile}$ one can apply the same independent-face
bound at half precision on every box, using
$G_Q\ge(c\beta^{-3/2})^{\#\{\rm off\ tree\ bonds\}}$.
The resulting cost is $e^{C n^4}$ for the tilt by
$\beta E_{\rm tile}/2$. For omitted sites whose first
face crosses a box boundary, retain half of each crossing
action before dropping the crossing factors. This allows
a tilt by a fixed positive multiple of their summed
squared norms at log cost $C n^4\ell/L$.

For omitted sites with first face internal to a box
the bad boxes have already been treated. On good boxes
(3) reduces the squared norms to at most twice the
Gaussian squares plus $C/L^2$ per site. The total number
of these omitted sites is at most $C n^4/L$. Each oriented
face is used at most once here. The Gaussian covariance
on them has norm at most two by the projection formula
below. The log moment of a sufficiently small positive
multiple of their squared norm is at most $C n^4/L$
by diagonalization. This proves (2) at the stated cost.

For each bad set the remaining estimates can therefore
be proved under a product of the good-box Gaussians,
extended independently to all boxes. Use nonnegative
squared errors before discarding the bad boxes. An event
of probability $e^{-c n^4\delta^4}$ still has probability
at most $e^{-c' n^4\delta^4}$ after all comparisons since
$\ell/L=o(\delta^4)$. Tree-invariant norms of frame
averages are used throughout.

## 3. Two vectors per site and a stable cutoff

In three independent colors the Gaussian scaled curls
are the orthogonal projection of standard normals onto
the open curl range, multiplied by
$(1-C_A/L)^{-1/2}$. This follows by the change of variables
from the injective off-tree curl. For the two coordinates
at any retained site their covariance in one color has
eigenvalues between fixed positive constants. Indeed if
$w$ is supported on the two faces, $B_{\rm full}^\dagger w$
has norm at least $|w|$ by their distinct private bonds,
where $B_{\rm full}$ uses **all** internal bonds. Its range
on bonds after taking the curl is the same as the tree-fixed
one by subtraction of a gradient. The norm of the full
curl is at most $\sqrt{24}$. Thus the projection of $w$
onto the curl range has norm at least $|w|/\sqrt{24}$.
Signs of the face rows do not affect the estimate.

For a real three-by-two input $Y$ write $\sigma(Y)$ for
its least singular value. On a pair of these Gaussian
columns,
$$
                 \Pr\{\sigma(Y)\le 4\delta\}\le C\delta^2 .          \tag{4}
$$
A unit two-column combination realizing the least value
has some coefficient of modulus at least $1/\sqrt2$.
Thus one column lies within $4\sqrt2\,\delta$ of the
span of the other. Conditional on the latter, the former
has covariance bounded below by a positive multiple of
the identity by the two-column lower bound. Its projection
normal to that span has bounded two-dimensional density.
Use the two choices and the area of the disk.

The Gram–Schmidt frame multiplied by a linear cutoff from
zero at $\sigma=\delta$ to one at $2\delta$, constant on
the two outside ranges, has norm at most one per vector
and Lipschitz constant $C/\delta$. To verify this, on full
rank write $Y=Q_2 R$ with the two orthonormal columns
$Q_2$ and positive upper triangular factor $R$.
In $dY R^{-1}=dQ_2+Q_2(dR)R^{-1}$ the strictly lower
part after multiplying on the left by $Q_2^T$ determines
the skew matrix $Q_2^T dQ_2$. The normal component is
the projection of $dY R^{-1}$ onto the orthogonal
complement. Thus $|dQ_2|\le C |dY|/\sigma(Y)$.
The oriented normal obeys the same bound by differentiating
the vector product. Since $\sigma$ is one-Lipschitz, the
product cutoff has the asserted bound along every segment,
including across intervals on which it is zero.

## 4. Concentration of whole-box averages

Use the counting norm divided by $n^2$ on the list of
site vectors, and pad the sites outside $I_Q$ with zero.
Orthogonal averaging replaces a site vector on each box
by its sum there divided by $v_Q$. For any function of the
Gaussian list with Lipschitz constant $b$ in the ordinary
Euclidean norm of independent standard normals, we use
the Gaussian Poincaré inequality $\operatorname{Var}\le b^2$
and upper concentration about the mean at excess $u>0$
by $\exp(-u^2/(2b^2))$. Both follow from the standard
Gaussian logarithmic Sobolev inequality by linearization
and the exponential tilt, respectively.

Each cutoff vector of §3 has mean zero by simultaneous
rotations. The same is true of the first Gaussian face
itself. Each component of their box average has Lipschitz
constant at most $C/(\delta\sqrt{v_Q})$. Indeed the
projection to curls has bounded norm, the two face lists
have bounded multiplicity, and averaging costs
$1/\sqrt{v_Q}$. The expected normalized norm of the
averaged list is thus at most $C/(\delta L^2)$ by Poincaré
and the squared sum. This norm has Lipschitz constant
$C/(\delta n^2)$, so it is at most $C\delta$ off
probability $e^{-c n^4\delta^4}$.
To remove the cutoff, take the normalized norm of the
sitewise function equal to one at $\sigma\le 3\delta$,
zero at $\sigma\ge4\delta$ and linear in between.
Its mean is at most $C\delta$ by (4), and the same
concentration applies. By (3) the discrepancy of the actual
frame from the cutoff Gaussian one is bounded by
$C/(L\delta)$ plus twice this exceptional indicator,
since $C/L<\delta$ eventually. Both errors cost at most
$C\delta$ in normalized norm. This proves the second
line of (1).

For the third line take the normalized norm of the
positive excess of the first Gaussian face length above
$C_0\sqrt\ell$. It has Lipschitz constant $C/n^2$ and
mean at most $\delta$ for large $C_0$ by the uniform
three-dimensional Gaussian tail. Use concentration and
(3). In particular the normalized norm of the first
Gaussian list is bounded with the same probability
by the same argument without a threshold.

Finally, in one color the sum over retained sites of
absolute differences of their first Gaussian variances
from $1/2$ is at most $C n^4/L$. Indeed extend the open
projections by zero on crossing faces and compare to the
periodic curl on side $n$. Their difference has rank
at most $C n^4/L$ by [open charts §3](../joint65_20261211/creutz_response_dec12.md),
since restriction to the internal faces maps the periodic
curl range onto the open one and the zero-crossing subspace
is common. Its trace norm bounds the sum of absolute
diagonal changes. The precision change costs another
$C n^4/L$. The periodic diagonal is $(1-n^{-4})/2$
by permutation symmetry and rank three at each nonzero
momentum. At variance $1/2$ the radial density is
$4r^2e^{-r^2}/\sqrt\pi$, giving the two stated means.

For the first moment take the normalized norm of the
differences of box-averaged lengths from $\mu_1$.
For the second use the norm of the differences of the
**root mean squares** in the boxes from $\sqrt{\mu_2}$.
Both are $C/n^2$-Lipschitz by the triangle inequality.
Their expected squares are bounded by $C/L$:
for the first use Poincaré at each box and the variance
comparison just proved, including the $O(1/L)$ fraction
of omitted sites. For the second the squared root mean
square has variance at most $C/v_Q$ by diagonalizing
the restricted covariance of norm at most two.
Use $|\sqrt z-\sqrt{\mu_2}|^2\le |z-\mu_2|^2/\mu_2$
for $z\ge0$, then the same variance comparison.
Apply concentration at excess $\delta$, restore (3)
in the normalized norm, and remove bad boxes.
Cauchy–Schwarz against the sum of the two root mean
squares converts the second conclusion into the
absolute average in (1). This proves all claims.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
