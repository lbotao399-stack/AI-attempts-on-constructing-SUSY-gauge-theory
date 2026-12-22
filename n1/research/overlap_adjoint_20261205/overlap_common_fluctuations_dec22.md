# A mixed boundary fluctuation estimate with the two physical marginals fixed

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **d3e828cac66f06aca6209143c9f125992290a936**.

## 1. Statement

Use [the common coordinates (1)–(8)](overlap_common_coordinates_dec22.md)
at **e49c89e5932b0bc50949be6ce78ba9afe921b57a** with both cuts,
the indicated fixed levels and $m=e^{-t}$ there. Write $\pi$ for
the lifted law $\mathbb P_m$ conditioned on the event that **both**
halves pass. This event has probability at least $1/2$. Given
$\xi$ the two marginals are equal by the symmetric split, the
reflection frames and the relative determinant. Use any two
probabilities $\rho,\sigma$ of $(\xi,X,Y)$ with the same
$(\xi,X)$ and $(\xi,Y)$ marginals as $\pi$. Assume that under
each the conditional mutual information of the halves satisfies
$$
 I(X:Y\mid\xi)\le C A\ell^3/\beta .
$$
This is the conditional relative entropy of the joint law
against the product of the marginals, integrated against the
common law of $\xi$. Then
$$
 \boxed{\displaystyle
  |\mathbb E_\rho G_m-\mathbb E_\sigma G_0|
          \le C\big[1+\sqrt{H H_0}+ A\beta^{-1-0.003}\big].}         \tag{1}
$$
Here $A=N^3$, $\ell=1+\log\beta$, $H=A\ell^2/\beta$ and
$H_0=A\beta^{-1-1/3000}$. In particular we keep the
quadratic term itself in this comparison. Its individual
absolute bound was $C H$.

## 2. Conditional entropy of a strip at the specified cut

Work on one end of $X$. Use $R_0=\lceil\beta^{0.05}\rceil$
and $L=\lceil\beta^{0.002}\rceil$. Let $x$ be the spatial
links $U_j$ for $0\le j<R_0$ in the specified temporal frames,
and $u=U_{R_0}$ the next spatial layer in those frames.
Use the conditional **pure** kernel $q(dx\mid \xi,u)$.
It is the following normalized product against probability
Haar. Its first factors are
$f(U_0(e)^{-1}G_e)e^{-\beta|U_0(e)-y_e|^2}$ per bond at
the end. Include all spatial faces at $0\le j<R_0$ and
all temporal faces from $j$ to $j+1$ in that range, including
the last ones at $u$. Their factors are the original $w$ times
$e^{-\beta|1-U_f|^2/2}$ of [gauge weight §1](gauge_weight.md).
In particular the temporal squared chords are $|U_j-U_{j+1}|^2$.
Only the auxiliaries at this end enter the kernel. Use any
probability on zero normalizers, which have zero measure
for the marginal being tested.

Under $\rho$ or $\sigma$, and also after including a reference
half $*$ drawn independently given $\xi$ with the marginal of
$X$ there, we claim
$$
 D_{\rm KL}\big(\mathcal L(x\mid \xi,u,Y,*)\Vert q(dx\mid\xi,u)\big)
                                               \le C A\ell^3/\beta . \tag{2}
$$
The left side averages over the predictors. To prove this,
before conditioning on the good set the actual gauge law obeys
$$
 D_{\rm KL}(\mathbb P_m\Vert\mathbb P_{\rm g})
      \le\log \mathbb E_{\rm g}
                  (d\mathbb P_m/d\mathbb P_{\rm g})^2
      \le C V\ell^{33}\beta^{-3/2},
$$
by [corner pressure (1)](overlap_corner_pressure_dec19.md)
at power two, since its clip bounds the true numerator.
Take at least $c N/R_0$ disjoint copies of the end strip in the
same direction, with starts in a third of the time circle,
leaving at least two whole layers between them. Include the
auxiliaries also at all opposite cuts. Use the actual conditional
split given links on both laws, which leaves this entropy
unchanged. In this argument retain the crossing temporal links
as exterior variables before the endpoint frame changes. For
fixed temporal links these changes and the inward temporal
frames are Haar-preserving changes of the spatial variables
independently by bond. Their only dependence beyond the spatial
variable is on the temporal links. They therefore preserve
conditional independence of the strips for the pure kernel.
Each strip has exactly the displayed kernel given the complement
and all auxiliaries. This follows directly from the split factor
for a crossing face. There are no other faces shared between
variable strips. One may use the individual frames on a strip
and its adjacent fixed layer to evaluate that kernel, leaving
all exterior links in the original frames.

By the entropy chain rule, the sum of the conditional costs
for the individual strips given the complement is at most
the full entropy. Dropping predictors except $\xi,u$ at each
diameter can only decrease each cost since its comparison
kernel uses just these variables. The resulting marginal
costs are equal by translation of the original law, with
spin signs restored by site signs. Thus the cost for **this**
end before the good restriction is at most
$C A R_0\ell^{33}\beta^{-3/2}$. This argument applies separately
in either orientation. Adjoining the binary event of the good
restriction as a predictor adds at most $\log 2$ in conditional
mutual information, and the event probability is at least
$1/2$. The resulting bound on the good law holds unchanged
for the common $(\xi,X)$ marginal. Adding $Y$ costs
$I(x:Y\mid\xi,u)\le I(X:Y\mid\xi)$ by the chain rule,
and $*$ costs nothing. This proves (2), using
$R_0\ell^{33}\beta^{-3/2}=O(\ell^3/\beta)$.

## 3. A linear test with data on the other half

In this strip use the real triplets $a_j(e)$ and their
magnitudes bounded by $q_j(e)$ from the coordinate proof.
Let $h$ be any real array of triplets determined by $\xi,Y,*$,
supported at $0\le j<L$, with
$$
       \|h\|_2\le C\sqrt A\,\beta^{0.003},
        \qquad \|h\|_\infty\le C\beta^{0.016}.
$$
We prove that for a fixed array $a^\circ(\xi)$,
$$
       \left|\mathbb E\langle h,\widetilde a_X-a^\circ\rangle\right|
                                      \le C A\beta^{-0.003}         \tag{3}
$$
under either coupling. The tilde is the clipping in coordinate
§4. In particular $a^\circ$ has no dependence on $u$ or on the
coupling.

For each spatial face put $c_f=\sqrt\beta(w_f-1)$, a real
quaternion. Let $D$ be the real derivative of the ordered
spatial face products at $w$, with a triplet $z_e$ varying
$w_e$ by $z_e w_e$. Use the counting Euclidean adjoint,
including all four real face coordinates. Consider the quadratic
function on strip triplets $a$
$$
  \|a_0\|_2^2+
    \tfrac12\sum_{0\le j<R_0\ {\rm layers}}
       \left(\|a_{j+1}-a_j\|_2^2+\|Da_j+c\|_2^2\right),
           \qquad a_{R_0}\text{ fixed}.                            \tag{4}
$$
Its Hessian $H_{\rm s}$ is the sum of the temporal matrix with
diagonal $3,2,\ldots,2$ and neighboring entries $-1$ and the
repeated spatial $D^\dagger D$. In particular it dominates
$c' R_0^{-2}$ by telescoping from the initial value and applying
Cauchy–Schwarz. Define
$$
         a^\circ=-H_{\rm s}^{-1}(D^\dagger c)_{\rm repeated},
                     \qquad v=H_{\rm s}^{-1}h .
$$
The gradient $g$ of (4) in the strip is $H_{\rm s}(a-a^\circ)$
minus $a_{R_0}$ in its last slot. We use the following bounds:
$$
 \begin{aligned}
       \|v\|_2&\le C R_0^2\|h\|_2,&
       \|v\|_\infty&\le C R_0^4\|h\|_\infty\le C\beta^{0.216},\\
       \|v_{R_0-1}\|_2&\le C L^{3/2} R_0^{-1}\|h\|_2.              \tag{5}
 \end{aligned}
$$
For the second, write $H_{\rm s}=B^\dagger B$ with the initial,
temporal and spatial rows of (4) including the factor $\sqrt2$
on the initial row. Conjugate by the exponential of distance
from a chosen bond times $\pm\epsilon/R_0$, using a nearest
incident position on the output rows. Either factor changes
by at most $C\epsilon/R_0$ in norm by bounded degree and range.
Sandwich the change of the product by $H_{\rm s}^{-1/2}$
on both sides. Its norm is at most $C(\epsilon+\epsilon^2)$
since $\|B H_{\rm s}^{-1/2}\|=1$. Thus the conjugated inverse
has norm at most $C R_0^2$. In a row at the chosen position
use Cauchy–Schwarz with the decreasing exponential, of squared
sum at most $C R_0^4$ by four-dimensional counting.
For the last bound diagonalize $D^\dagger D$. In each
eigenvalue the temporal inverse has entries between zero
and the corresponding zero-eigenvalue inverse. Positivity
follows by the discrete minimum principle and comparison by
the inverse difference formula. In its last row the latter
inverse has entries $(2j+1)/(2R_0+1)$ by the tridiagonal
recurrence. Sum over $j<L$ with Cauchy–Schwarz. Thus by
coordinate (1)
$$
        |\langle v_{R_0-1},a_{R_0}\rangle|
                   \le C A L^{3/2}\beta^{0.003}R_0^{-1/2}
                   \le C A\beta^{-0.019}.                           \tag{6}
$$

## 4. A change of one integration variable per unmarked bond

We prove the bound on $\mathbb E\langle v,g\rangle$ needed in
(3) using the exact pure kernel of §2. Let $b$ denote its
negative log density before normalization. We detail the
support near the bump boundary.

Form a list of local magnitudes consisting of all $q_j(e)$
through $R_0$, the magnitudes of $c_f$ repeated in each layer,
and $\sqrt\beta\,|y_e-w_e|$ at the first layer. The sum of
fourth powers is at most $C A R_0^3$ by coordinate (1).
For each variable bond take $M$ to be one plus the sum of
these magnitudes in the spatial and temporal faces and first
factor incident to that bond, including the bond itself.
These neighborhoods have bounded size and overlap, so
$$
                 \sum_{\rm variable\ bonds} M^4\le C A R_0^3 .
$$
Mark bonds with $M>\beta^{0.3}$ and the additional first-layer
bonds marked by the bump test in coordinate §1. Their total is
at most $C A(R_0^3\beta^{-1.2}+\beta^{-1})\le C A\beta^{-1}$.
The number of possible masks is at most
$\exp(C A\beta^{-1}\ell)$ by the binomial count on $C A R_0$
positions. Keep $v$ on unmarked bonds and replace it by zero
on the others, calling the result $v'$. The linear gradient of
(4) is bounded on a bond by $C M$, even on marked bonds. Thus
$$
     |\langle v-v',g\rangle|
       \le C\beta^{0.216}(A\beta^{-1})^{3/4}(A R_0^3)^{1/4}
       \le C A\beta^{-0.49}.                                       \tag{7}
$$

Put $\delta=\beta^{-0.26}$. For $|\lambda|\le\delta$ change
each link of the variable array by
$$
       U_j(e)\longmapsto
       \exp\left(\lambda v'_j(e)/\sqrt\beta\right)U_j(e),
$$
using imaginary quaternions in the exponential. Write
$\Phi_\lambda x$ for the changed array. At fixed predictors
of (2) and a fixed mask this change is Haar preserving and
injective. We use its restriction to that mask. Every changed
spatial or temporal face originally has chord at most
$C\beta^{-0.2}$ by its incident unmarked bond test. Its
motion is bounded by $C\beta^{-0.544}$ by (5), and so it
remains in a fixed positive neighborhood for the convolution
$w$. For a changed first factor the denominator
$1-240^2|U_0(e)-G_e|^2$ of $-\log f$ is at least $\beta^{-0.05}$
originally. It stays at least half that along the change.
Unchanged factors do not need lower bounds.

For either sign the following uniform first variation suffices:
$$
 \left|
 \frac{b(\Phi_{\pm\delta}x)-b(x)}{\pm\delta}
                       -\langle v,g\rangle\right|
                                           \le C A\beta^{-0.04}.    \tag{8}
$$
Here are the terms of this estimate. In a face with reference
links $w_e$ the real coordinate of $U_j(e)w_e^{-1}-1$
is $-q_j(e)^2/(2\beta)$. For a spatial face the scaled chord
vector $\sqrt\beta(U_f-1)$ equals
$c_f+(Da_j)_f$ up to $C M^2/\sqrt\beta$. Its derivative at
zero is $(Dv'_j)_f$ up to
$C M\|v'\|_\infty/\sqrt\beta$, by the ordered product including
inverse orientations. For a temporal face use the vector
$\sqrt\beta(U_{j+1}-U_j)w_e^{-1}$ with the same estimates
and first term $a_{j+1}-a_j$. At the first factor the vector
$\sqrt\beta(U_0-y_e)w_e^{-1}$ has imaginary part $a_0$ and
real part bounded by $C M$. Its derivative has imaginary
part $v'_0$ up to $C M\|v'\|_\infty/\sqrt\beta$ and real
part of at most this error. This yields precisely the initial
coefficient in (4), including the absence of a factor $1/2$.
The errors in the derivative of the Wilson and Gaussian
squares total at most
$$
 C\beta^{-1/2}\|v'\|_\infty \sum_{\rm bonds} M^2
       \le C\beta^{-1/2+0.216} A R_0^2\le C A\beta^{-0.18}.
$$
The Hessian in $\lambda$ of these squares along the whole change
costs at most $C\|v'\|_2^2$ by the bounded-degree products,
$|U_j|=1$ and $|y_e|\le 2$ on changed first factors for large
$\beta$. Thus the Taylor remainder after division costs at most
$C\delta R_0^4 A\beta^{0.006}\le C A\beta^{-0.054}$.
For the convolution use bounded derivative of its log on the
specified neighborhood, and for the single bump use the derivative
bound $C\beta^{0.1}$ along the change. Together their cost
after division is at most
$C A(R_0+\beta^{0.1})\beta^{-1/2+0.216}$.
Apply (7) to finish (8).

At fixed predictors integrate
$\exp[b(x)-b(\Phi_{\pm\delta} x)]$ on the tested subset
against $q$. For each mask the integral is at most one
because it is the normalized pure density integrated over
the changed subset. Use the whole mask count, without
requiring disjoint images. The good marginal ensures that
the subset used in (8) has full conditional probability in
(2). More precisely one may integrate over the local
inequalities in coordinate (1) and the bump mark count
alone, since those are functions of $x,\xi,u$. Applying the
entropy inequality to the two signed changes gives
$$
        |\mathbb E\langle v,g\rangle|
          \le C A\beta^{-0.04}
               + C A\delta^{-1}\ell^3/\beta\le C A\beta^{-0.04}.
$$
This calculation does not differentiate a fermion density,
the mask, or a characteristic function of admissibility.
Together with (6) it proves the desired statement for
unclipped $a_X$. Clipping costs at most
$$
   C\sqrt A\,\beta^{0.003}
            \sqrt{A L^3\beta^{-0.02}}\le C A\beta^{-0.004}
$$
by coordinate §4. This proves (3).

## 5. The pair difference

Use the independent reference $*$ at fixed $\xi$ as in (2).
Center both arguments of coordinate (7) by $\widetilde a_*$.
After expansion of the real quadratic form the two pure
terms have identical expectations under the two couplings.
For the mixed term use
$h=h(\widetilde a_Y-\widetilde a_*)$ of coordinate (8).
Apply (3) at either end separately. It replaces
$\widetilde a_X-\widetilde a_*$ in that pairing by
$a^\circ(\xi)-\widetilde a_*$ at total cost at most
$C A\beta^{-0.003}$ per coupling. This remaining expectation
uses only the common law of $\xi,Y,*$. Multiply by $2/\beta$
and add the errors in coordinate (7). This proves (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
