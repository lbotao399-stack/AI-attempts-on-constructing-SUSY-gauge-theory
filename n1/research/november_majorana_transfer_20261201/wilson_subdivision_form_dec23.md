# A squared deficit from all failed Wilson scales

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14 and C18
at B08. Human operator Li Botao. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Target and base](wilson_subdivision_target_dec23.md).
Use the [conditional comparison (1)–(4)](wilson_subdivision_gaussian_dec23.md)
at **f702be0ab4223ca37a00ac46fee15bf95df05db5**.

## 1. Box and subdivision

Let $\epsilon=g^{1/6}$, $\rho=\epsilon^{-2}$ and $R=\lfloor 1/g\rfloor$.
Use the boxes of [the orbit estimate §2](wilson_orbit_signed_dec22.md)
with sides in $[R,2R]$. In a box $B$ of $n_B$ sites let $E_B$
be the sum of squared fundamental chords of all internal plaquettes.
Fix the exterior with the weight hypothesis of conditional comparison
§1. Constants below are independent of the exterior.
Let $L$ be the largest dyadic integer at most $\epsilon^{-1}$,
and $L_0$ the smallest one at least $\epsilon^{-2/3}$.
For small $g$, $L_0<L$. Tile the strict interior from one corner
by full $L$-cubes, leaving at most $C(L/R)n_B$ sites uncovered.
In each such cube form all aligned dyadic subcubes down to $L_0$.

On a cube of side $l$ use the two tests of conditional comparison (1)
at $L=l$, with constant $C_3$ there. A rough cube fails the first
test. A smooth failure passes both tests. Retain any other cube
that is reached. Start from side $L$ and subdivide each reached
rough cube or smooth failure into its sixteen children. At the
bottom leave a failed cube uncovered. The minimum over trial
fields in the test makes the subdivision independent of the
field subsequently used in a quadratic form.

At each scale let $F_l$ count the smooth failures among **all**
aligned cubes there, even below a retained cube. Declare the box
to pass if
$$
 \begin{aligned}
 E_B&\le C_0 g n_B,\\
 l^4 F_l&\le (\epsilon l)^3 n_B
               &&(L_0<l\le L,\ l\ {\rm dyadic}),\\
 L_0^4 F_{L_0}&\le\epsilon^2 n_B .
 \end{aligned}                                                       \tag{1}
$$
For sufficiently large fixed $C_0$ the conditional probability is
$$
              \boxed{\Pr\{B\text{ fails}\}
                       \le e^{-c\epsilon^{40/9}n_B}.}               \tag{2}
$$

Indeed for the first failure bound the numerator using the action
$2E_B$ on internal faces. In the denominator take all internal
links within chord $g$ of identity. The internal action per site
is at most $C g^2$, the touching boundary faces cost at most
$C/R$ per site, and the Haar cost in negative log per site is
at most $C(1+|\log g|)$. The exterior-only factors cancel.
Use the log variation hypothesis for the full internal diameter.
The resulting upper log cost per site is
$$
 -2 C_0/g+C(1+|\log g|+\epsilon^{-17/8}+1/(Rg^2))\le-c/g,
$$
on choosing $C_0$ after the absolute surface constant.
This comparison uses no smoothness on boundary plaquettes.

For a failed count at side $l$, let $u=(\epsilon l)^3$ above
$L_0$ and $u=\epsilon^2$ at $L_0$. At least
$k=\lfloor u n_B/l^4\rfloor+1$ specified cubes must occur for
some choice among at most $n_B/l^4$ cubes. The event is empty
if $k$ exceeds their count. Otherwise use (2) of conditional
comparison at this scale only, obtaining
$$
       (e/u)^k e^{-c k l^{1/3}}
        \le \exp(-c' u l^{-11/3} n_B).
$$
The logarithmic loss per cube is smaller than $c l^{1/3}/2$
eventually since $l\ge L_0$ and $u\ge\epsilon^2$.
Above the bottom, $u l^{-11/3}=\epsilon^3 l^{-2/3}\ge
\epsilon^{11/3}$. At the bottom the lower bound is
$2^{-11/3}\epsilon^{40/9}$. Sum over the at most
$C(1+|\log\epsilon|)$ scales. The factor is absorbed since
$\epsilon^{40/9}n_B\ge c\epsilon^{-176/9}$. No independence
of overlapping cubes on different levels has been used.

## 2. Squaring the local loss

On a passing box give each site of a retained cube of side $l$
weight $w(x)=1/l$ and each uncovered site weight $w(x)=1$.
We claim
$$
              \boxed{\sum_{x\in B\ {\rm sites}}w(x)^2
                                      \le C\epsilon^2 n_B.}         \tag{3}
$$
The initial collar costs $C L/R\le C\epsilon^5$ per site.
Retained top cubes cost at most $L^{-2}\le4\epsilon^2$ per
site. On each level the number of rough cubes is bounded by
$a^{-2}l^2 E_B$ since their internal face sets are disjoint.
For $l>L_0$, retained children of failures at side $l$ cost
at most $4/l^2$ per site they occupy. Hence their total squared
weight divided by $n_B$ is bounded by
$$
       \frac4{l^2}
        \left(a^{-2} C_0 g l^6+(\epsilon l)^3\right).
$$
The dyadic sums cost at most $C(g L^4+\epsilon^3 L)\le C\epsilon^2$.
The unretained bottom sites cost at most
$a^{-2} C_0 g L_0^6+\epsilon^2\le C\epsilon^2$ per box site.
These bounds also apply when the action is concentrated in only
one branch. In particular we did not require the top rough fraction
$C g L^6$ to tend to zero.

The estimate persists with a changed fixed constant when at most
$16\epsilon^2 n_B$ more sites are uncovered by removing whole
retained cubes. In particular, for at most $\epsilon^2 n_B/L^4$
specified points choose around each a cube of $L$ sites per side
contained in the box, allowing the point on its boundary.
Remove all retained cubes meeting any of these chosen cubes.
Each chosen cube meets at most sixteen aligned top cubes, so
the deleted sites satisfy the same budget. Write $U_B$ for the
whole uncovered set, also including the previously uncovered
sites. It contains each chosen point cube.

## 3. Pairing the weight with the same trial field

Use $K_B$ and $K_{U_B}$ for the original kinetic forms with
both endpoints inside the respective sets. Let $P$ retain only
the interior rows of the remaining cubes. With some fixed $C_*$
and $h_0=(\alpha_*-C_*\epsilon)g^2$ we prove, on every passing
box including the permitted deletions,
$$
 \boxed{K_B(v)+\rho\|(P D_0v)_B\|_2^2
             \ge h_0\|v_B\|_2^2+\tfrac12 K_{U_B}(v).}              \tag{4}
$$
Normalize $\|v_B\|_2^2=n_B$. In a counterexample
$K_B(v)<2\alpha_* g^2 n_B$ since $K_{U_B}\le K_B$. For
$f(x)=|v(x)|$, the scalar mean $\bar f$ is at most one.
Use [the counting Sobolev bound (5)](wilson_orbit_signed_dec22.md)
on the rectangle. Its use of the scalar reverse triangle inequality
is valid with any unitary link and seam. Then
$$
 \begin{aligned}
 \|f\|_4^2
 &\le 2 n_B^{1/2}+C K_B(v)
 \le C n_B^{1/2}(1+g^2 R^2)\le C' n_B^{1/2},\\
 \sum_{x\in B\ {\rm sites}} w(x)|v(x)|^2
 &\le \|w\|_2\|f\|_4^2\le C''\epsilon n_B .
 \end{aligned}                                                       \tag{5}
$$
The energy on a retained cube costs at least
$(\alpha_*-C_3/l)g^2$ times its squared column norm by
conditional comparison (1), since $\rho\ge l^2$.
Subtracting half the kinetic energy of $U_B$ preserves every
retained term. On the uncovered sites the entire missing
coefficient is $\alpha_*$ and $w=1$. Thus the left side of
(4) minus the last term on its right is at least
$$
 g^2\left(\alpha_* n_B-
 \max(C_3,\alpha_*)\sum_{x\in B\ {\rm sites}}w(x)|v(x)|^2\right).
$$
Choose $C_*>\max(C_3,\alpha_*)C''$. This contradicts failure
of (4). Homogeneity supplies the result for every column.
In particular the same event (1) works for every point list
within the deletion budget. A larger list requires the additional
rank estimate in [the signed calculation](wilson_subdivision_signed_dec23.md).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
