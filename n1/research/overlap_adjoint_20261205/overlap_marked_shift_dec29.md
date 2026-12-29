# Marking a corrected equation and the velocity that hits it

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap E12.2.
Operator Li Botao, author OpenAI Codex GPT-6, 29 December 2026 research packet.
Input [1f570e6060a155ef025de5c1c61821738b899b94](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1f570e6060a155ef025de5c1c61821738b899b94).

The mixed clover and ordinary contacts in
[Marked clover (1)–(2)](overlap_marked_clover_dec29.md) were computed
without external equation slots. We give an explicit contact prescription
when those slots are also present. This note proves the finite identities.
The [single-path estimate](overlap_marked_match_dec29.md) and
[compensation](overlap_equation_compensation_dec29.md) specify the
limiting domain and the remaining finite choice. Keep the full
measure, orientation, coupling, and four spin transitions in those
sources. No invertibility assumption occurs in the identities.

## 1. A translation in the original Grassmann variables

Work first at fixed gauge links. Write $\lambda$ as a column, with
left Grassmann derivatives. With the positive exponent put
$$
 K=CD,\qquad S(\lambda)=\lambda^T K\lambda/2,\qquad K^T=-K.
$$
This is the original half-overlap $D$ and charge matrix $C$.
For the stack $F$ of transported rows **before** $D$, including
their factors $a^{-1/2}$, use odd sources $\xi$ on the left.
The symbol $\xi$ is reserved in this note for these sources.
Write $s=-C^{-1}F^T\xi$, $s^T C=\xi^T F$. Then
$$
 P_s=\exp\{\xi^T F D\lambda-\xi^T F D C^{-1}F^T\xi/2\}
     =\exp\{S(\lambda+s)-S(\lambda)\}.                              \tag{1}
$$
In particular the square is formed once on the **entire** stack,
including off-diagonal entries. Let $I$ be Berezin integration
against $e^S$ with the original order and no division. Let $T_s$
translate the argument $\lambda$ to $\lambda-s$. A triangular
change of variables gives
$$
                     I[P_s O]=I[T_s O].                            \tag{2}
$$
For instance the coefficient of an ordinary source
$\eta^T\sqrt a V\lambda$ after translation contains the ordered
mixed form $\xi^T\sqrt a F C^{-1}V^T\eta$. This checks the sign
against [Contacts (1)](overlap_joint_schedule_contacts_dec26.md).
One can also expand (2) at fixed rank. Only unmatched ordinary
rows and the output can fill compulsory slots. No cancellation
of a Pfaffian was made. In particular the translation remains
valid when $I[1]=0$.

In (2), $O$ is the product on the other arguments and is written
as an even polynomial using the original source rule. For a mark
on this list use $X_L O$ for differentiation of the specified
factors, and similarly for a gluino shift. Everything not varied
is carried along with its sources. In the application the marked
factors are the displayed clovers and ordinary measurements.
A jointly measured Borel multiplier is held outside differentiation.
This is not a formula for differentiating a Borel function.

## 2. Two velocities and the ordinary positions

Use the actual normalized commuting-spinor velocity of
[Finite (1)–(3)](full_amputated_susy_contacts_dec07.md) and
[Marked §1](overlap_marked_action_dec29.md). In components the
two odd derivations are
$$
 Q_f=b^\ell\partial_\ell,\qquad Q_g=v(\lambda)X .
$$
Here $b=2 Z_N\gamma(F_{\rm cl})\,\epsilon/(h_N t_N)$ with the
original clover, commuting spin profile $\epsilon$ and projected
charge. The gauge notation is per left link derivative $X$,
with the sum over bonds, colors and the two endpoint velocities
understood. Each $v$ is linear in $\lambda$, with the actual
one-link transport and coefficient $Z_Ng^2/(2h_Nt_N)$. Keep
both choices of endpoint and the inverse-path signs. We use the
**original** relative coefficient one. The positive derivative
current has factors $-1,-q_N$ in the same order.

Put $W=T_s O$ and $v_s=v(s)$. For an original marked ordinary
or even factor in $O$, the gluino derivative gives $I[T_s(Q_{f,L}O)]$
exactly. The gauge derivative gives
$$
            I[(v(\lambda)-v_s) T_s(X_L O)] .                       \tag{3}
$$
Retain $I[v(\lambda) T_s(X_L O)]$ in the completed action. The
term removed is **minus** $I[v_s T_s(X_L O)]$. It is the exact
hit of an equation on the velocity, on one of its two endpoints,
with all other hits still present. It is supported on that bond
in the lifted test and the equation site. In particular a velocity
on the interior of a transporter uses the actual bond and its
original tangent. The hit need not be at the terminal of that
transporter.

## 3. One or more marked equation positions

For a subset of marked equation labels split $s=r+t$, with
$r$ containing just the marked labels. Use the connected
difference before coefficient extraction as in Marked (1).
Thus the multiplier for a mark meeting this subset is
$$
         (QP_s)P_s^{-1}-(QP_t)P_t^{-1}.                            \tag{4}
$$
Each inverse here is a finite source inverse with constant term
one. This operation differentiates the shared square in (1) once,
including occurrences touching both marked and unmarked labels.
Applying (2) gives the following formulas.

* For the gluino mark the answer is $I[b^TKr\,W]$. Keep this
  entire term in the contact removed. It is the original direct
  gluino-equation hit, with its sign before field-order reversal.
  Indeed $b^\ell\partial_\ell(S(\lambda+s)-S(\lambda))=b^TKs$.
* For the gauge mark write a dot for $X$ on $r,t,K$, leaving
  $\lambda$ fixed. Set $\dot S(u)=u^T\dot K u/2$. Define
  $$
    A_r=\dot S(\lambda)-\dot S(\lambda-r)+\dot t^T K r
        =\lambda^T\dot K r-r^T\dot K r/2+\dot t^T K r .
  $$
  The result after (2), before integration by parts, is
  $$
          I[(v-v_s)(A_r+\dot r^\ell\partial_\ell S(\lambda)) W].
                                                                    \tag{5}
  $$
  To verify it, translate **both** logarithmic derivatives by
  the full $-s$. Their two arguments $\lambda+s,\lambda+t$
  become $\lambda,\lambda-r$. The derivatives of the arguments
  give $\dot s^\ell\partial_\ell S(\lambda)$ and
  $\dot t^\ell\partial_\ell S(\lambda-r)$ with opposite signs.
  The last term in $A_r$ is their common unmarked part. It would
  be lost upon forming the square separately on the two lists.

Since $(v-v_s)\dot r^\ell$ is even, integrate the left derivative
of $e^S(v-v_s)\dot r^\ell W$ in $\lambda^\ell$. Write the resulting
contribution of (5) as the sum of a retained row and a removed row,
respectively given by
$$
 \begin{aligned}
    {\cal R}_r&=-I[v\,\dot r^\ell\partial_\ell W],\\
    {\cal C}_r&= I[(v-v_s)A_r W
       -(\partial_\ell v)\dot r^\ell W
       +v_s\dot r^\ell\partial_\ell W] .                           \tag{6}
 \end{aligned}
$$
The term from differentiating $v$ is essential even when every
unmarked velocity has zero ordinary mean. With the coefficient
on the left, $\dot r^\ell$ is odd and the derivative is left.
The last term in (6) has a **plus** sign. Equations (3) and
(6) distinguish an equation hit on the velocity from the
differentiated adjustment of the equation itself.


## 4. What is local in the two subtractions

As a consistency check mark the whole equation stack and all
the displayed factors of $O$. Ignore any spectator dependence
on links in this differentiation. By the chain rule the retained
gauge row in (3) and (6) is exactly
$$
           I[v X(T_s O)] .                                        \tag{7}
$$
Here $X$ acts just on the original marked factors and on $s$.
The gluino row is $I[b^\ell\partial_\ell T_s O]$ with differentiation
of just the marked ordinary factors. In particular a *partial*
mark on the equation side keeps the derivative of its own $F$.
The derivative does not redistribute to the other transporter
in an equation to ordinary pair. The reduction is linear in the
set of disjoint marks only **after** the incident terms in
(4)–(6) have been assigned. Counting the whole raw incident
coefficient of a shared square once per position would count
one occurrence twice.

All removed terms have a specified incidence. In a fine lattice
chart let $u$ denote the site of an equation end, $e$ a bond and
$z$ the velocity site on $e$. In (3), in the last term of (6),
and whenever $v_s$ occurs, at least one equation sits at $z$.
The derivative of the velocity in (6) similarly forces the
column of $\dot r$ to sit at $z$. The gluino direct term $b^T K r$
is local between the clover site in $b$ and the equation.
The two $\dot K$ terms use the link derivative of the original
kernel, local between the equation site, the other leg and $e$.
Finally $\dot t^TKr$ is local **between the two equation ends**.
Its tangent can be on the interior of a macroscopic path. It is
wrong to collapse the velocity of this last term to either
terminal. All local statements here are in the corresponding
arguments of the *lifted* test, which keeps the path and any
separate bond argument.

Here is a precise finite-order interpretation on the lists of
[Match §1](overlap_marked_match_dec29.md). Keep the spin transitions,
actual paths, sites, kernels and the joint graph test unchanged.
In any one of the stated incidences in a kernel, replace the smooth
test dependence in the close coordinates by a Taylor polynomial at
their common base. Use the actual displacement moments on a local
periodic lift. For two ends take one end as base. For $\dot K$ one
may take the bond as base. For an exact endpoint hit on a bond
the displacement is at most one spacing. If the test has no smooth
dependence in a chosen argument keep its full value and use the
kernel support statement only. No Taylor expansion of a Borel test
is involved.

For fixed list length and fixed $t,d$, the Taylor error for sufficiently
large fixed order is $O(a)$ in the projected variation used below.
Indeed [Stencil §6](overlap_complete_breaking_dec26.md) and the
chain estimate of [Incidence §2](overlap_variation_incidence_dec27.md)
give exponential locality on the admitted support, including the
one-link derivative. Equivalently truncate the chains as in
[Paths §2](overlap_unmasked_paths_dec28.md). Beyond $C(1+y)^2$
fine bonds the loss is smaller than any fixed power of $a$.
At every fixed placement expand by
[Contacts (1)](overlap_joint_schedule_contacts_dec26.md), also for
the additional original letters in (5)–(6). Each fine half form
is bounded. The full centered coefficients are bounded in integrated
norm by a polynomial in $1+y$ by
[Variation (1)](overlap_joint_schedule_variation_dec26.md), using
only distances at least one. The retained columns obey its (7).
All the remaining costs together are at most $C a^{-J}$ for some
finite $J$ independent of Taylor order. To see this, there is a
fixed number of site sums, each with $O_d(a^{-4})$ terms, at most
$O_d(a^{-1})$ choices on each varied path, bounded link and tangent
matrices and only fixed powers of $a$ and the running parameters.
At fixed $t$ the number of output slots is fixed. No estimate in
this count uses a cancellation across sites. The remainder of
degree $h$ costs at most $C_h a^{h+1}(1+y)^{2h+2}$ on the retained
chains. Any integer $h>J+1$ suffices, as $y$ grows logarithmically
in $1/a$. This deliberately coarse bound makes no claim to the
orders in [Designated §4](overlap_completed_designated_dec28.md)
for other products.

These subtractions are identities at the cutoff with the original
common signed denominator. Equations (3), (5) and (6) record how
to recover the raw action. They give no separate bounded limit
for each removed coefficient. The next estimates use the retained
terms and a further finite mixing. In particular (7) does not
assert that a bare variation on an equation has zero limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
