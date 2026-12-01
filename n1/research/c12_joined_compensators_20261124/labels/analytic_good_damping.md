# Analytic good weights retain an explicit damping reserve

**24 November 2026. Human operator: Li Botao (`lbotao399-stack`).
AI author: ChatGPT, GPT-6 Astra Pro, literature-audit subagent.**

Issue 46; continuing Issue 27. Wilson--Majorana, bounded C12/C13 input.
Immutable scientific input: `4afe352b91ec4deee2944fc347680fc0d9c4bc6d`.
This note strengthens the complex good-weight estimate of
[the analytic soft-partition theorem](../../stage40_locality_20261124/background/analytic_soft_partition.md).
It uses that theorem's exact weights and its existing coarse radii.
The independent reviewer of this lemma is identified in the packet's
review record; its author does not independently review this lemma.

The conclusion is a pointwise bound at fixed real fine links and fixed
real coarse center, with every local coarse Taylor coefficient summed.
It does not differentiate or normalize the changing physical gauge law.

## 1. A scalar complex estimate with a damping term

Use the scalar variables `x,z` from section 2 of the input proof.
Let `k>=1` be an integer and assume

\[
 x\ge0,\qquad |z-x|\le\frac1{4k}.
 \tag{1}
\]

Then

\[
 \boxed{\quad
 \operatorname{Re}(z^k)\ge\frac{x^k}{2}-2,
 \qquad |e^{-t z^k}|\le e^{2t}e^{-t x^k/2}
                      \quad(t\ge0).
 \quad}                                                     \tag{2}
\]

The parameter `t` in (2) is an ordinary nonnegative real weight power.
The exponential itself defines that power, so no complex-root branch is
chosen.

**Case `x>=1`.** The real part of `z` is positive. Its modulus and phase
therefore satisfy

\[
 \begin{split}
 |z|&\ge x-\frac1{4k}
                  \ge x\left(1-\frac1{4k}\right),\\
 |\arg z|&\le
  \arctan\frac{1/(4k)}{x-1/(4k)}
                  \le\frac1{4k-1},\\
 k|\arg z|&\le\frac{k}{4k-1}\le\frac13.
 \end{split}                                                \tag{3}
\]

The integer Bernoulli inequality and `cos u>=1-u^2/2` give

\[
 \begin{split}
 \left(1-\frac1{4k}\right)^k&\ge1-\frac{k}{4k}=\frac34,\\
 \cos(k\arg z)&\ge1-\frac1{18}=\frac{17}{18},\\
 \operatorname{Re}(z^k)
   &=|z|^k\cos(k\arg z)
     \ge\frac{17}{24}x^k\ge\frac12x^k.
 \end{split}                                                \tag{4}
\]

This proves a stronger bound than (2) in this case.

**Case `0<=x<=1`.** Now

\[
 |z|^k\le\left(1+\frac1{4k}\right)^k
           \le e^{1/4}
           =\sum_{j=0}^{\infty}\frac{4^{-j}}{j!}
           \le\sum_{j=0}^{\infty}4^{-j}=\frac43.
 \tag{5}
\]

Consequently

\[
 \operatorname{Re}(z^k)\ge-|z|^k\ge-\frac43
                         \ge\frac{x^k}{2}-2,
 \tag{6}
\]

because `x^k/2-2<=-3/2`. Equations (4) and (6) prove the first
inequality in (2). Taking `exp[-t Re(z^k)]` proves the second.

## 2. The existing local coarse radius already meets the hypothesis

Retain, without change, the input proof's choices

\[
 t_0=\frac1{122688\pi^2},\qquad
 r^2\ge\frac2{t_0},\qquad
 k=\left\lfloor\frac{t_0r^2}{2}\right\rfloor\ge1,
 \tag{7}
\]

and

\[
 \rho=\frac23\log\left(1+\frac{g^2}{432t_0}\right),
 \qquad \sigma=\frac\rho2>0.
 \tag{8}
\]

At a fixed real field and coarse center, the real scalar `x` in (1)
is the existing dimensionless cell chord in the exponent of the weight:

\[
 \frac{\displaystyle\sum_{e\in x}
          \|\mathbf1-E_e(\bar U)^{-1}U_e\|^2}{g^2r^2}.
 \tag{9}
\]

Here the `x` under the sum is the input proof's cell label; the scalar
proof in section 1 is applied to the entire nonnegative expression (9).
The holomorphic continuation uses the trace expression from equation
(1) of that proof. Its complete coarse variation on the outer
12-coordinate polydisc of radius `rho` is bounded by

\[
 \frac{216(e^{3\rho/2}-1)}{g^2r^2}
     =\frac1{2t_0r^2}\le\frac1{4k}.
 \tag{10}
\]

The last inequality follows from `2k<=t_0r^2`. Thus no smaller coarse
radius is needed to apply (2).

## 3. Every coarse Taylor coefficient with the damping retained

For the analytic power of a good weight use the full expression

\[
 \exp\left[-t\left(
  \frac{\sum_{e\in x}\|\mathbf1-E_e(\bar U)^{-1}U_e\|^2}
       {g^2r^2}\right)^k\right],\qquad t\ge0.
 \tag{11}
\]

There are exactly twelve coarse coordinates: all three Pauli
coordinates of each of the four outgoing coarse links. Cauchy's
coefficient estimate on the outer polydisc (8), followed by the sum at
its half radius, has the factor

\[
 \prod_{j=1}^{12}\left(\sum_{n=0}^{\infty}2^{-n}\right)
                         =2^{12}.
 \tag{12}
\]

Equations (2), (10), and (12) therefore prove

\[
 \boxed{\quad
 \left\|(w_x^{\rm good})^t\right\|_{
                      \sigma,\mathrm{all\ coarse\ coefficients}}
 \le2^{12}e^{2t}\exp\left[-\frac t2\left(
  \frac{\sum_{e\in x}\|\mathbf1-E_e(\bar U)^{-1}U_e\|^2}
       {g^2r^2}\right)^k\right].
 \quad}                                                     \tag{13}
\]

On the left, the analytic power is precisely (11). On the right, all
fine and coarse fields are evaluated at the fixed real center. The
norm sums the canonical Taylor coefficients, including their Taylor
factorials. No supremum over the integrated fine fields is taken
before applying (13).

In particular, for `t=1`, the complete coarse coefficient norm retains
one half of the original real good-weight damping. The same conclusion
holds at any final radius smaller than `sigma`. For a specified finite
product of these weights, submultiplicativity gives the product of
(13), charging its constant once per selected cell. Shared coarse
arguments cause no extra independence assumption in this inequality.

## 4. Exact scope

This is an analytic damping estimate for the already defined local
weights, not a Gaussian product measure theorem. It does not assert
that a good auxiliary label imposes a hard bound on the underlying
fine field. It also supplies no estimate for derivatives of the
physical or reference probability density with respect to coarse
fields. Such derivatives must be retained separately in a physical
connected expansion.

The radius (8) is the existing coupling-dependent positive radius; no
fixed positive radius as `g` tends to zero is asserted. The bound may
be integrated against a fixed real law when the remaining majorants
are integrable. Unrestricted exterior auxiliary labels must first be
summed exactly, rather than charging (13) at every exterior cell.

All configurations, Haar factors, fermion sources, and original
normalization factors remain in the original integral. This lemma
does not complete C12, C13, or any physical continuum milestone.
