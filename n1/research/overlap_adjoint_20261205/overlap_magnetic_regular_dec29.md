# Smooth magnetic kernel and the reduced Dirac gap

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, U14. Li Botao, operator. OpenAI Codex GPT-6 /root,
proof and formalization, 29 December 2026 UTC.
Input `ae3440635784d00782ff093777e9a56336aede50`. [Lean replay](MagneticRegular/README.md).

## 1. Weak equation and magnetic translations

Fix the reflected connection $A_\mu$ and positive perturbation
$\epsilon$ from [Reference §§1–2](overlap_magnetic_reference_dec28.md)
with the choice of [PatchChoice](NativeGrid/PatchChoice.lean).
Write $P$ for the common limiting projection of
[Limit §2](overlap_magnetic_limit_dec29.md) on the square-integrable
spin and color columns of the half-open unit cube. It has complex
rank four. For the Euclidean Clifford matrices $\gamma^\mu$ and
$\nabla_\mu f=\partial_\mu f-i[A_\mu,f]$ retain
$\mathrm{continuumDirac}\, f=\gamma^\mu\nabla_\mu f$.
The inner product is linear in its second argument.
[RegularWeak](MagneticRegular/RegularWeak.lean) tests a column $X$
against every smooth section $f$ satisfying the adjoint transitions,
$$
 \langle X,\gamma^\mu\nabla_\mu f\rangle=0 .
$$

For an integer translation $k$, `twistRead` gives the transition
from $x$ to $x+k$, and `fiberAct` its adjoint action.
[RegularPull](MagneticRegular/RegularPull.lean) transports a test back
by its inverse. The central sign cancels in the adjoint action.
For a smooth compactly supported test $f$ on the cover,
$$
\begin{aligned}
 \mathrm{colorPull}(l,\mathrm{colorPull}(k,f))
   &=\mathrm{colorPull}(k+l,f),\\
 \mathrm{periodTest}(f)
   &=\sum_{\substack{k\in\mathbb Z^4\\\mathrm{translations}}}
      \mathrm{colorPull}(k,f),\\
 \gamma^\mu\nabla_\mu\mathrm{periodTest}(f)
   &=\mathrm{periodTest}(\gamma^\mu\nabla_\mu f).
\end{aligned}
$$
On any compact set only a finite set of translates meets the support.
The last equality follows from the edge transformation, first for a
unit shift, then for the inverse, then by integer induction
[here](MagneticRegular/RegularChain.lean) and local finite summation
[here](MagneticRegular/RegularPeriodTest.lean).

Extend $X$ from the cube to $u=\mathrm{seamExtension}(X)$ using the
same transitions. Unitarity and the disjoint half-open tiling give
$$
 \int_{\mathbb R^4}\langle u(x),f(x)\rangle\,d^4x
 =\int_{[0,1)^4}\langle X(x),\mathrm{periodTest}(f)(x)\rangle\,d^4x .
$$
Thus $\int_{\mathbb R^4}\langle u,\gamma^\mu\nabla_\mu f\rangle\,d^4x=0$
for all such $f$, with no restriction on the diameter of its support.

## 2. Smoothness by iterating the dual equation

For $p\in\mathbb R^4$ take the exact Fourier convention of
[RegularPhase](MagneticRegular/RegularPhase.lean) and
[RegularPairing](MagneticRegular/RegularPairing.lean),
$$
 \mathrm{coverRead}(u,f,p)
  =\int_{\mathbb R^4} e^{-2\pi i p_\mu x^\mu}
       \langle u(x), f(x)\rangle\,d^4x .
$$
The Hermitian Clifford action satisfies
$(\gamma^\mu p_\mu)^2=|p|^2\,1$.
Testing with the plane wave times $f$ gives
$$
 2\pi i\,\mathrm{coverRead}(u,\gamma^\mu p_\mu f,p)
    = \mathrm{coverRead}(u,\gamma^\mu\nabla_\mu f,p).
$$
Apply this identity to each $\gamma^\nu f$ in the orthonormal
Euclidean frame. With $p\ne0$, multiply by the corresponding
component $p_\nu$, sum with the Euclidean metric and divide by $|p|$.
Using $2\pi\ge1$ gives the estimate of
[RegularDecay](MagneticRegular/RegularDecay.lean),
$$
 |p|\,|\mathrm{coverRead}(u,f,p)|
 \le\sum_{\substack{\nu\in\{1,2,3,4\}\\\mathrm{Euclidean\ frame}}}
 |\mathrm{coverRead}(u,\gamma^\mu\nabla_\mu(\gamma^\nu f),p)|.
$$
This holds at $p=0$ by nonnegativity. Each new test remains compactly
supported and smooth. [RegularEdge](MagneticRegular/RegularEdge.lean)
uses the original weighted theta series and the Cayley link to prove
this at every derivative order. Starting with the integral of the
absolute pairing at order zero, induction on the order $j$ gives
$$
 \sup_p (1+|p|)^j|\mathrm{coverRead}(u,f,p)|<\infty .
$$
For a derivative of order $j$ use the bound at $j+5$ and
$(1+|p|)^{-5}\in L^1(\mathbb R^4)$.
[RegularDual](MagneticRegular/RegularDual.lean) proves almost
everywhere inversion by testing against smooth compactly supported
scalars and interchanging the integrals twice.
[RegularMoment](MagneticRegular/RegularMoment.lean) gives a smooth
representative by differentiation of the inverse transform.
Pairing against a real cutoff times each constant fiber vector and
conjugating recovers the cutoff column. The representatives agree
pointwise wherever their cutoffs are one, by continuity and full
support of volume.

For the smooth representative the connection terms cancel in the
derivative of the spin current. Componentwise in the Euclidean frame,
$$
 \partial_\mu\langle\gamma^\mu u,f\rangle
 =\langle\gamma^\mu\nabla_\mu u,f\rangle
   +\langle u,\gamma^\mu\nabla_\mu f\rangle .
$$
Indeed the color transport in both entries is the same isometry and
commutes with the spin matrices. Each derivative integrates to zero.
Testing the resulting equation with a real test function times
$\gamma^\mu\nabla_\mu u$ shows
$\|\gamma^\mu\nabla_\mu u\|^2=0$ pointwise
[by continuity](MagneticRegular/RegularStrong.lean).
Integer translates preserve null sets, so the almost everywhere
transition law also holds everywhere. Two continuous sections
agreeing almost everywhere in the cube agree on the whole cover.

By [CellKernel](MagneticLimit/CellKernel.lean), $PX=X$ implies the
weak equation, and every twice continuously differentiable harmonic
section belongs to the range of $P$ upon restriction. Consequently
[RegularKernel](MagneticRegular/RegularKernel.lean) and
[RegularFour](MagneticRegular/RegularFour.lean) give
$$
\begin{aligned}
 PX=X
 &\iff \mathrm{weakCell}(\epsilon,X)\\
 &\iff X\ \text{has a unique smooth twisted harmonic representative},\\
 \operatorname{ran}(\mathrm{modeMap})
 &=\{ f\in C^2\mid \mathrm{periodicColor}(f),\
                       \gamma^\mu\nabla_\mu f=0\}\\
 &=\{ f\in C^\infty\mid \mathrm{periodicColor}(f),\
                       \gamma^\mu\nabla_\mu f=0\},\\
 \dim_{\mathbb C}\operatorname{ran}(\mathrm{modeMap})&=4 .
\end{aligned}
$$
Here `modeMap` sends a fixed column to its unique pointwise
representative. Restriction is its inverse on this space.
Uniqueness applied to sums and complex multiples proves linearity.

## 3. From the lattice identity to the closed graph

For side $n$ use the reference occupied projection $F$, plus
projection $P_+$ and half-overlap $D_F$ of
[BothTrials](MagneticGrid/BothTrials.lean). The two reflections are
isometries. Expanding their product in the inner product gives
$$
\begin{aligned}
 2D_F-1&=(2P_+-1)(2F-1),\\
 \langle v,D_F w\rangle+\langle D_F v,w\rangle
    &=2\langle D_F v,D_F w\rangle,\\
 \langle v,2nD_F w\rangle+\langle 2nD_F v,w\rangle
    &=n^{-1}\langle 2nD_F v,2nD_F w\rangle .
\end{aligned}
$$
For the corner samples of smooth sections, lift both entries by
the same cell isometry. [RegularScaled](MagneticRegular/RegularScaled.lean)
uses the strong convergence on the common sequence of sides for
both columns and both images. The last right side tends to zero.

Write $Y=\gamma^\mu\nabla_\mu X$ weakly if
$$
 \langle X,\gamma^\mu\nabla_\mu f\rangle+\langle Y,f\rangle=0
 \quad\text{for every smooth twisted } f .
$$
This is `weakGraph`. The image of every smooth test is a smooth test.
A vector orthogonal to all smooth tests therefore lies in the weak
kernel and has a smooth representative by §2. Pairing against that
representative gives zero norm. Thus $Y$ is unique. The graph is
closed by passage to the limit in the two inner products.

By §2 the orthogonal complement of all smooth test images is
$\operatorname{ran}P$. Hence their closure is $\ker P$.
Let $PY=0$ and choose smooth tests $v_j$ with
$\gamma^\mu\nabla_\mu v_j\to Y$. Subtract $Pv_j$ using its smooth
representative. The images are unchanged and $Pv_j=0$ now. By
[Limit (2)](overlap_magnetic_limit_dec29.md),
$$
 \|v_j-v_k\|\le\frac{96}{\epsilon}
    \|\gamma^\mu\nabla_\mu v_j-\gamma^\mu\nabla_\mu v_k\| .
$$
Their limit in $\ker P$ has weak derivative $Y$. Conversely testing
a weak derivative against smooth zero modes gives $PY=0$.
For any other solution $X$, the difference belongs to the kernel,
so adding its smooth representative to every $v_j$ approximates
$(X,Y)$ in graph norm. Thus for the full weak domain,
[RegularClosure](MagneticRegular/RegularClosure.lean) proves
$$
 \operatorname{ran}(\gamma^\mu\nabla_\mu)=\ker P,\qquad
 \frac{\epsilon}{96}\|X-PX\|\le\|\gamma^\mu\nabla_\mu X\|.
$$

## 4. Bounded resolvent on the punctured disk

For $PY=0$, [RegularReduced](MagneticRegular/RegularReduced.lean)
constructs the unique solution in $\ker P$ as
$\mathrm{reducedGreen}(Y)$, of operator norm at most $96/\epsilon$.
For a complex $z$ with $|z|<\epsilon/96$ the map
$$
 X\longmapsto\mathrm{reducedGreen}(Y+zX)
$$
on $\ker P$ contracts by at most $96|z|/\epsilon<1$.
For general $Y$ use $Y-PY$ in this fixed point, and for $z\ne0$
add $-z^{-1}PY$ to the solution. The resulting $X$ satisfies
$$
\begin{aligned}
 (\gamma^\mu\nabla_\mu-z)X &= Y,\\
 zPX &=-PY,\\
 (\epsilon/96-|z|)\|X-PX\|&\le \|Y-PY\|,\\
 \|X\|&\le\left(|z|^{-1}+(\epsilon/96-|z|)^{-1}\right)\|Y\|.
\end{aligned}
$$
The same bounds applied to the difference give uniqueness.
[RegularDisk](MagneticRegular/RegularDisk.lean) and
[RegularBound](MagneticRegular/RegularBound.lean) apply to every
square-integrable right side. This separates zero from the rest of
the spectrum of the fixed auxiliary magnetic Dirac operator.
The physical Hamiltonian acts in a different space. The actual
stationary source, the interacting marked ratio and the common
physical sector remain necessary for the lattice mass-gap theorem.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
