# The joint spin action on the sixteen local measured columns

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November estimates of §§7–16 and 118–120 used
in the common schedule, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955, and the cited adjoint
inputs. Use the massless SU(2) adjoint Majorana overlap,
periodic fundamental links, antiperiodic spin in all four
directions, zero angle with trivial imposed center, all
saturated terms and the original single vacuum denominator.
Take the cutoff limit at fixed period before the selected
period limit at the same physical scale.

* [Table §§1–4, (1)–(3)](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Moments §2, (2)](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Spatial test §2](overlap_slice_target_dec23.md)
  **ac920b7f11814c6c1ee7133805c94b1ae757c1d0**.
* [Clover test, local tags](overlap_clover_target_dec23.md)
  **fe76f85c087579e8a32ea9deabfe34052bbbe72e**.
* [Clover multiplier (1)–(2)](overlap_edge_clovers_dec23.md)
  **4ad99cdf9a9acfa936ddf223a5d45a1918927f6f**.
* [Internal species, response and symmetry](overlap_slice_limits_dec23.md)
  **e938808b5d70171fad5248117706f18b2176841a**.
* [Clover spin action](overlap_clover_limits_dec23.md)
  **c2834d2c752bd5dc88558d8447b396e6eb5d6f54**.
* [Fixed limit §§1–5, (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.

## 1. Joint response and the obstruction to a direct sum

Use the local columns of Table §1 in the order
of Moments §2, namely the six clover columns $Y=F/g$,
the six columns $P=(YY^T)^{-1/2}Y$ with the given
rank convention, then the three frame vectors and
the first scaled face of Spatial test §2. They
multiply **either** ordinary **or** corrected
equation rows in the original units. Their limiting
matrix of adjoint dot products is $G$ of Moments
(2), by Table §§1 and 4. All calculations of means
below are in the defining Gaussian integral for
this matrix. Table proves the use of those means
in the fluctuating measure at fixed retained level,
with error $C_{t,d}y^{-1/60}$ in (1) and (3)
there. Fixed limit and Volume then take the
common limits. We use no positive-mass trajectory
from the older tests.

In this integral write $X_{12},X_{13}$ for
the scaled faces starting in the two negative
directions of the indicated planes as in Moments.
The four last columns are, off a set of measure zero,
$$
 \frac{X_{12}}{|X_{12}|},\qquad
 \frac{X_{13}-(X_{13}\cdot X_{12})X_{12}/|X_{12}|^2}
      {|X_{13}-(X_{13}\cdot X_{12})X_{12}/|X_{12}|^2|},
 \qquad\text{their oriented normal},\qquad X_{12}.
$$
Here the dot and the length use the supplied
Euclidean adjoint metric. For one fixed color
the covariance of $X_{12}$ and $Y_{12}$ is
exactly $\kappa$ of Moments §2. Indeed for the
forward plaquette multiplier there the scalar
factor of $X_{12}$ is $e^{-\mathrm i(k_1+k_2)}$
and that of $Y_{12}$ is
$(1+e^{-\mathrm i k_1})(1+e^{-\mathrm i k_2})/4$.
Multiplying the conjugate of the former by the
latter and retaining the part even in each momentum
gives $\cos^2(k_1/2)\cos^2(k_2/2)$. The remaining
factor is $(u_1+u_2)/u$ with
$u_\mu=4\sin^2(k_\mu/2)$ and
$u=\sum_{\substack{\mu=1,\ldots,4\\\mathrm{axes}}}u_\mu$.
It is even in each momentum. At a different
plane the covariance is zero by reflection
in an axis in that plane outside $\{1,2\}$.
Thus
$$
  \mathbb E_{\rm G}(X_{12}\cdot Y_{12})=3\kappa>0,\qquad
  \mathbb E_{\rm G}(X_{12}\cdot Y_{13})=0.                           \tag{1}
$$
The plane variance is in $(0,1/2)$ by Clover
multiplier (2). The same reflection argument
applies to $P$ since reflecting a clover axis
acts on the right by an orthogonal plane matrix.
The three frame columns also need their joint
means, already specified by the single Gaussian
integral of Moments. No independent sampling of
the two families is allowed.

In particular the rule fixing the last four
columns while rotating both six-plane families
separately fails on the original mixed contact.
Take a proper quarter turn taking plane $12$
to $13$. Test one equation and one ordinary
label with a nonzero common profile pairing and
spin pairing. The slot factor changes from
$3\kappa$ to zero. Neither a different spin
basis nor the change of positions fixes this
difference. Each older restricted law remains
invariant on its own.

## 2. Rank on the original sixteen columns

The joint real Gaussian vector of $Y$ and the
two $X$ columns has a strictly positive density
in all its coordinates. For one color a linear
relation of zero variance would have a combined
curl row with integral of its squared norm divided
by $u$ equal to zero. The row is a trigonometric
polynomial and hence vanishes identically. In
position space the positive $\nu$ bond based at
$\hat\mu$ occurs with coefficient $1/4$ in the
clover of the increasing plane $\mu\nu$, relative
to the unit face. It occurs in no other clover
and in neither of the two negative faces. Thus
all six clover coefficients vanish. Each of
the two negative faces has a private bond in
its second direction displaced by $-\hat1$
and by the negative second step. Both remaining
coefficients vanish. The colors are independent
copies. This proves the density assertion.

Consequently the joint matrix $G$ is positive
definite. In fact, zero squared norm of a real
combination means that the resulting adjoint
column vanishes almost surely. It vanishes
identically on the open set with $Y$ of full
row rank and the two $X$ linearly independent,
by continuity and the positive density. Fix $Y$.
Scale $X_{12}$ by a positive scalar. The frame
is unchanged, so the fourth coefficient in
that family vanishes. Rotate the two $X$ by
arbitrary proper color rotations, still with
$Y$ fixed. The combination of the three frame
columns must be a fixed vector under every
rotation. Hence it vanishes and all three
coefficients vanish. For the remaining
combination $Yv+Pw$ with six-component
coefficient vectors $v,w$, positive scaling
of $Y$ gives $Yv=Pw=0$ on this open set.
Every orthonormal three-frame of rows can be
taken for $Y$, for which $P=Y$, so $v=w=0$.
In particular the contact rank is sixteen,
including the four directions outside the
two plane families.

## 3. A rotation in the original coordinates

Write the Gram matrix in its given metric as
$$
        G=\begin{pmatrix}A&B\\B^T&D\end{pmatrix}
$$
for the twelve plane and four spatial labels.
Thus $A$ is the two-type matrix of Moments §2
tensored with the six-plane metric, $D$ is
the displayed four-species matrix there, and
$B$ consists of the **actual joint** dot products
of that section. These formulas specify all
coefficients by convergent finite Gaussian means
with the stated curl covariance. By §2 both
$A$ and $D-B^T A^{-1}B$ are positive definite.

For a rotation $u$ in $\operatorname{Spin}(4)$
write $R$ for the two copies of its Euclidean
two-form action on the plane directions.
In the coefficient space a local reading is a
pair $(v,w)$ of a twelve-component and a
four-component column, so its squared norm is
$$
  (v+A^{-1}Bw)^T A(v+A^{-1}Bw)
               +w^T(D-B^TA^{-1}B)w .
$$
The joint action preserving the prescribed
plane action and acting trivially on the
four species modulo the planes is
$$
       \boxed{\displaystyle
          (v,w)\longmapsto
          \big(Rv+(R-1)A^{-1}Bw,\ w\big).}                          \tag{2}
$$
Indeed $R^T A R=A$. Formula (2) preserves the
given bilinear pairing by polarization, also
for complex labels by linearity. It composes
by multiplication of $R$ and is continuous.
Conversely the image of $(0,w)$ must pair with
every $(Rv,0)$ exactly as $(0,w)$ pairs with
$(v,0)$. This forces its first component in
(2) if the last component is $w$. Equivalently
the four directions $(-A^{-1}Bw,w)$ transform
as internal species. There is no change in any
measured reading or subtraction at the identity.

In particular $X_{12}-Y_{12}$ is orthogonal
to all twelve plane columns. For the six
$Y$ columns this follows from the covariance
calculation in §1 in each color. Joint Gaussianity
then gives independence of the difference
from the entire $Y$, hence zero mean dot product
also against every $P$. Thus the fourth spatial
reading goes to
$$
               X_{12}-Y_{12}+R Y_{12},                             \tag{3}
$$
where the last term means the clover on the
rotated plane direction. This identifies a
specific nonzero change in the original basis.
For the oriented normal all plane projections
vanish, since simultaneous sign reversal of
the Gaussian inputs preserves the normal and
changes the sign of both $Y$ and $P$.

## 4. All fixed local words

Use the spin matrix $S$ of Clover spin action
on both kinds of spinor, with $SC^{-1}S^T=C^{-1}$
for the original charge matrix $C$. Equivalently
on the column of tests contracting the spinor
by transpose, use the corresponding dual action.
Every equation-first mixed pairing has spin
factor $C^{-1}$ and local factor $G$ at the
same position. Under simultaneous translation
and rotation, the common diagonal and its
volume element are preserved. By (2) and
the spin identity the whole mixed entry is
unchanged after pullback of the profiles.
There is no local equation square, ordinary
surplus or shared ordinary birth on these
columns in the limiting exponent of Table.
The entries with the other measured families
are zero before and after the linear change.

Apply the same change to every occurrence,
including two local rows on identical profiles.
The finite exponential and extraction in
Table (3) preserve all graded order and reversal
signs. This proves the joint law on arbitrary
fixed lists of these labels. The same proof
works when the two labels of each pair carry
a common product of tests in other variables,
by Volume (4) and tensor approximation. It uses
the limiting integrals of the actual sources,
since each transformed local row is a fixed
linear combination of the same sixteen actual
rows. The coefficients in (2) are independent
of the cutoff, period, exterior fields, source
degree and tests. There is no multiplication
by an inverse at a singular gauge configuration.

This establishes a continuous action with the
specified mixing on the measured point labels.
It does not rotate a fixed microscopic plaquette
into a tilted microscopic plaquette, change
the physical current normalization, or identify
a charge on an open color component.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
