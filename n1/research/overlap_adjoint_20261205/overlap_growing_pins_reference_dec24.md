# Removing the transported free quadratic in every source degree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C15, C17, C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the scale comparison](overlap_growing_pins_scale_dec24.md),
[locality (1)](overlap_growing_pins_locality_dec24.md) and
[the thermal frames](overlap_growing_pins_pressure_dec24.md)
through **a09aa0caca449b45bc75acbea63338fce0ac6216**.
Use $P=0$, $M=\varnothing$, $\Pi=0$ throughout.
Keep all fine and retained tags in $\theta$, with no extra rows.

## 1. Reference on the actual arrays

Work first in the descending color frames, transporting every
fine color slot to its $b$-root by its own $Q_b$ path.
The tag transformation is the dual one, represented by the
same real orthogonal matrices. In each cell $Q_b$ is then
the constant row $b^{-2}$ on site entries. The retained
frames remain at their roots. Let $K^0$ denote $K_s$ of
locality §1 on identity links with the **same** spin seam,
mass and torus. It is scalar in color. On the block $X,Y$
of all external slots based in those cells, multiply its color
identity by adjoint transport to $X$ from $Y$ along a
shortest coarse path. Use a fixed tie breaking for unordered
pairs and reverse the path in the transposed block. On a
diagonal block keep the identity. Call this skew matrix
$K_{\rm ref}$, rotating the slots back for use in the original
frames. No spin signs are attached again to the transports.
In descending frames the reference uses only the retained
gauge array.

For $p=p_\varnothing$, $Z=Z_\varnothing$ from the original
body, put
$$
 \mathcal R(\theta)=e^{-\theta^T K_{\rm ref}\theta/2}
                              \mathcal P_\varnothing(\theta),
 \qquad \varepsilon=\beta^{-\kappa/12}.
$$
This is multiplication by a polynomial of constant term one,
with exact inverse of opposite sign. For any $n$ distinct
fine and retained slots $J$ of even size, in either frame,
$$
 \boxed{\displaystyle
   Z^{-1}\int |[\theta_J]\mathcal R|\,d\mu_\beta
             \le (C\varepsilon)^n e^{-cD(J)/b}.}                    \tag{1}
$$
Here $D(J)$ is the least total pairing distance as in locality.
This estimate includes $n=0$, when the coefficient is $p$.
In particular the estimate makes no division by $p$.

## 2. Operator comparison on two cells

Let $r=\lceil K_2 b(1+\log\beta)\rceil$ as in pressure §2,
increasing $K_2$ below as needed. Mark a cell $X$ if there
is a rough face within $10r$ of it. Assign the weight
$\rho_X=\sqrt b$ if marked and $\rho_X=\varepsilon$ otherwise.
For the actual comparison $K_s$ with $b^{-1}P_{\widehat B}$
in its precision, and coarse graph distance $d_b$, one has
$$
 \|(K_s-K_{\rm ref})_{XY}\|
               \le C\rho_X\rho_Y e^{-c d_b(X,Y)}.                   \tag{2}
$$
The norm is on the **whole block**, including all fine source
slots. First, each block has the bound $C b e^{-c_0 d_b(X,Y)}$
by scale (2) and its weighted version, the uniformly bounded
operator norm of $F$, and the block support of the rows.
For $K_{\rm ref}$ the color transport has norm one, so this
applies also to that matrix. This proves (2) on two marked cells.
For $d_b(X,Y)>r/(4b)$, use half this exponential to absorb
$b/\varepsilon^2$ by increasing $K_2$.

For the remaining case suppose $X$ unmarked, interchanging
$X,Y$ if necessary. Use the fine axis-ordered gauge of
pressure §2 around $X$. In the $2r$ neighborhood the fine
links differ from identity by at most $C r\beta^{-\kappa}$.
Each $Q_b$ block there has norm difference at most
$C b r\beta^{-\kappa}$ from its flat value. The difference
between $L_s^{-1}$ and its thermal flat counterpart from $Y$
to $X$ is at most
$$
                   C b^2(r\beta^{-\kappa}+e^{-c r/b}).
$$
Indeed the same insertion of the $2r$ projection on the
two sides of the difference as in pressure (3) applies,
since both cells lie within $r$ of $X$. The changes of the
external rows cost at most $C b r\beta^{-\kappa}$ in operator
norm before multiplication by the inverse. Returning to
the descending frames in those two cells involves rotations
of size at most $C b r\beta^{-\kappa}$ from identity too.
In the axis-ordered gauge the coarse reference transport
has at most $r$ fine steps within the same neighborhood,
so its norm difference from identity is at most
$C r^2\beta^{-\kappa}$. Endpoint changes of frames act by
isometries on the comparison. These facts give
$$
 \|(K_s-K_{\rm ref})_{XY}\|
       \le C\big(b r^2\beta^{-\kappa}+b^2 e^{-c r/b}\big)
       \le C'\beta^{-\kappa/5}.                                     \tag{3}
$$
Use $b^3\le\beta^{3\kappa/4}$ and absorb the squared logarithm.
Take the $19/20$ power of (3) and the $1/20$ power of
$C b e^{-c_0 d_b}$. The resulting power of $\beta$ is at
most $-19\kappa/100+\kappa/80<-\kappa/6$, proving (2)
since $\rho_X\rho_Y\ge\varepsilon^2$.
All the changes were estimates in operator norm before
any sum over external coordinates.

## 3. Conditional costs of endpoint marks are unnecessary

Use (2) and divide the $X,Y$ block by $\rho_X\rho_Y$.
After multiplying by $z^{d_b(X,Y)}$ as in
[distance §1](overlap_growing_pins_distance_dec24.md),
the block row and column norm sums are bounded uniformly on
a circle $|z|=e^{c'}$ for sufficiently small $c'>0$.
The determinant bound and the minimum power argument give
$$
 \left|\operatorname{Pf}(K_s-K_{\rm ref})_{J_0}\right|
   \le C^{|J_0|}e^{-c'D(J_0)/b}
                      \prod_{u\in J_0\ \mathrm{slots}}\rho_{X(u)} , \tag{4}
$$
where $X(u)$ is the cell of the slot. This avoids a loss
of $b^4$ per fine end in the direct part.

In the [alternating formula (3)](overlap_growing_pins_paths_dec24.md)
use the scaled restriction of locality §3 and replace just
the direct matrix by $K_s-K_{\rm ref}$. This is exactly the
effect of the exterior exponential in $\mathcal R$.
To integrate (4) expand
$\rho_X\le\varepsilon+\sqrt b\,\mathbf1_{\{X\ \mathrm{marked}\}}$.
If $h$ remaining slots require marks and $q$ distinct
auxiliary pairs are visited, the integrated positive
Pfaffian with these requirements, in units of $Z$, is at most
$$
             A^q e^{-c_4\beta^{3/4}(q+h)/r^4}.                      \tag{5}
$$
Indeed each requirement has a witness within $12r$ fine
steps of its assigned site, including the visited pairs
in $\widehat B$. In greedy selection each requirement
excludes at most $Cr^4$ others because there are only
twelve fine, twelve retained and six auxiliary pairs or
slots of the respective kinds per fine location. The
witness lists have at most $Cr^4$ faces each. Use
[integral (1)](overlap_growing_pins_integral_dec24.md)
and the unit site domination as in locality (3).

The sum over endpoint marks costs at most
$(\varepsilon+\sqrt b\, e^{-c_4\beta^{3/4}/r^4})^{|J_0|}
\le(2\varepsilon)^{|J_0|}$. Since at most $2q$ external
slots lie on the visited paths, extracting $\varepsilon^n$
costs at most $\varepsilon^{-2q}$ more. The remaining ratio
of the geometric majorant is bounded by
$$
   2 A\varepsilon^{-2}\max(1,C_5 b^5)^2
                         e^{-c_4\beta^{3/4}/r^4}<1/2 .
$$
This proves (1) with half of the path exponent reserved
for the total distance. There is no conditioning on the
probability of the prescribed coarse array in (5).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
