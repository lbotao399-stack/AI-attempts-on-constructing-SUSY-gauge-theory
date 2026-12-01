# Absolute-frequency support of the complete joint boundary

Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Human operator: Li Botao. Date: 25 November 2026.
Task: `october-pure-reproduction`, issue 112.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

This unit reconstructs the original C05/C06 frequency identity and
Schwartz estimates, then the `Shift.Closing` passage from monotone-height
half-spaces to the full forward cone. The full Lorentz covariance
`Urs.rotation` is an explicit input; its C07–C09 producer remains a
separate obligation. The input boundary and its complete joint-test
topology are those reconstructed in
[strict-time continuation](relativistic_continuation_derivation.md).

Source pins:

- Committee: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
- Standalone: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
- Mathlib: `81a5d257c8e410db227a6665ed08f64fea08e997`.

All field labels, word positions and momenta remain in the original full
spaces. The calculation does not replace the absolute variables by
relative variables.

## 1. Original joint-test and Fourier conventions

The source's `Points n` is the real Euclidean space of all \(n\)
spacetime positions. `Joint n` is its complex Schwartz space.
`Distn (Points n)` consists of continuous complex-linear functionals
on that whole test space. The evaluation contains no conjugation of
the test. The original table is `S`; `v : Fin n → S.Union` is the
complete tuple of its original union labels. `F : Waves S` is the
strict-time family, and `W : Surface S` is its joint boundary.

The original `Probe.size i j f` is the Schwartz seminorm
\[
\operatorname{Probe.size}\,i\,j\,f
=
\sup_x \|x\|^i
\left\|\operatorname{iteratedFDeriv}_{\mathbb R}^{\,j}f(x)\right\|.
\]
Here the derivative is the complete continuous multilinear map,
with its operator norm. Convergence in `Joint n` means convergence
in every one of these seminorms. [Product]

The original `Probe.plane` and `Probe.hat` obey
\[
\begin{aligned}
\operatorname{plane}(b,p)&=\exp\!\bigl(i\langle b,p\rangle_{\mathbb R}\bigr),\\
(\operatorname{hat}f)(p)
&=\int \exp\!\bigl(-i\langle b,p\rangle_{\mathbb R}\bigr)f(b)\,db .
\end{aligned}
\]
The source obtains this exact radian convention by applying the
Mathlib Fourier transform at `Probe.collapse p`, where
\[
\operatorname{Probe.q}=2\pi,\qquad
\operatorname{Probe.collapse}(p)=(2\pi)^{-1}p.
\]
The original four-dimensional spacetime gives
\(\dim_{\mathbb R}(\operatorname{Points}n)=4n\).
Its inverse `Probe.port` is
\[
(\operatorname{port}f)(x)
=(2\pi)^{-4n}
  \int \exp\!\bigl(i\langle p,x\rangle_{\mathbb R}\bigr)f(p)\,dp .
\]
The source proves both
\[
\operatorname{port}(\operatorname{hat}f)=f,
\qquad
\operatorname{hat}(\operatorname{port}f)=f.
\]
The distribution transform is defined on the test argument:
\[
\operatorname{Distn.fourier}(W.W\,n\,v)(f)
=
W.W\,n\,v(\operatorname{hat}f).
\]
Thus no additional \(2\pi\) factor may be inserted in the later
exponential identity. [Tests]

The original `Heights n` consists of the real heights of all \(n\)
insertions. `east n` requires strict increase, whereas `sunrise n`
requires weak increase. Neither condition requires the absolute heights
to be positive. `dawn y = place 0 y` puts those heights in the time
direction. The source's `rate n` has value \(i.\mathrm{val}\) at
\(i:\operatorname{Fin}n\).

The source's `F.restricted v y x` is the complete strict-time
\(n\)-point function. Its tested value and real-height test derivative
are
\[
\begin{aligned}
F.\operatorname{psi}(v,y,f)
&=\int F.\operatorname{restricted}(v,y,x)f(x)\,dx,\\
\operatorname{Waves.clock}(y)f
&=-i\,\partial_{\operatorname{dawn}y}f .
\end{aligned}
\]
Here \(\partial_{\operatorname{dawn}y}\) differentiates the test in
the full joint direction `dawn y`. `F.Lines` gives exactly
\[
\frac{d}{dt}F.\operatorname{psi}(v,y+t a,f)
=
F.\operatorname{psi}
 \bigl(v,y+t a,\operatorname{clock}(a)f\bigr)
\]
whenever the height is strict. `F.Bounds` supplies the actual
integrability of the displayed test pairing. [Ridge]

## 2. Uniform control when the entire test varies

The source's `F.Breathes` supplies, for each fixed full word \(v\),
an integer \(m\) and \(C\ge0\), before the heights or real positions,
such that
\[
\|F.\operatorname{restricted}(v,y,x)\|
\le C k^{-m}
\]
whenever \(0<k\le1\) and every increasing pair of heights has gap
at least \(k\).

The prior boundary calculation constructs the source's
`Waves.toll f C m`, a continuous function of the entire test,
with
\[
\operatorname{toll}(0,C,m)=0,
\qquad
\left|F.\operatorname{psi}(v,y,f)\right|
\le \operatorname{toll}(f,C,m)
\quad (y\in\operatorname{east}n).
\]
After evaluating the original coefficient
\(\|\operatorname{coal}(1,j)\|=|(-1)^j/j!|=1/j!\),
its exact formula is
\[
\operatorname{toll}(f,C,m)
=
C\sum_{j=0}^{m}\frac{
 \operatorname{weight}(\operatorname{moves}j\,f)}{j!}
+
C\operatorname{weight}(\operatorname{moves}(m+1)\,f).
\]
The original `weight f` equals \(\int|f|\).
`moves j` is the \(j\)-fold original `clock (rate n)`.
The finite Taylor construction, not a claim of a bounded norm on
Schwartz space, supplies this estimate. [Osc]

C05's `tendsto_psi` uses precisely
\[
\begin{aligned}
&F.\operatorname{psi}(v,u(t),g(t))
 -F.\operatorname{psi}(v,u(t),f)\\
&\hspace{12mm}
=F.\operatorname{psi}(v,u(t),g(t)-f),\\
&\left|F.\operatorname{psi}(v,u(t),g(t)-f)\right|
\le\operatorname{toll}(g(t)-f,C,m)\longrightarrow0 .
\end{aligned}
\]
Only eventual strictness of \(u(t)\) is needed for this estimate.
Therefore a known fixed-test limit at the varying heights passes to
any \(g(t)\to f\) in the full Schwartz topology. The same word is
retained throughout; the constants may depend on that word. [C05]

## 3. Compactly supported exponential multiplication in all seminorms

For a compactly supported original joint test \(f\),
`lifts u f hf` is the source's actual Schwartz test
\[
(\operatorname{lifts}(u,f,hf))(x)
=
\exp\!\bigl(\langle u,x\rangle_{\mathbb R}\bigr)f(x).
\]
Its closed support is contained in that of \(f\).
The compact-support premise is necessary here: this exponential
is not asserted to multiply every Schwartz test into another Schwartz
test. [Sol]

C05 proves that a smooth family of tests with one common compact support
is continuous in every Schwartz seminorm. For each derivative order,
`smooth_jets` first proves joint smoothness of the complete derivative
map. On the common compact support, `Spark.packing` passes from local
joint convergence to uniform convergence by a finite subcover.
Outside that compact set the test vanishes on a neighborhood, so every
derivative vanishes there. Multiplying by \(\|x\|^i\) on the compact
set proves continuity in `Probe.size i j` for every \(i,j\).
[SparkLimit] [C05]

Within the original lemma below, `F` denotes a family of tests.
For its direction \(d\), fixed test \(g\) and family
\(F(t,x)=\exp(t\langle d,x\rangle)g(x)\), C05's
`tendsto_exp_slope` proves
\[
\frac{F(t)-F(s)}{t-s}
\longrightarrow
\bigl(x\longmapsto\langle d,x\rangle F(s,x)\bigr)
\]
in all Schwartz seminorms.

The source uses the smooth divided difference `dslope exp 0`.
Its auxiliary scalar function \(c\) is
\(c(x)=\langle d,x\rangle_{\mathbb R}\), read in \(\mathbb C\).
The actual auxiliary smooth family is
\[
l(t,x)
=
\operatorname{dslope}(\exp,0)((t-s)c(x))\,c(x)\,F(s,x).
\]
For \(t\ne s\), the identity
\[
(t-s)c(x)\,
\operatorname{dslope}(\exp,0)((t-s)c(x))
=
\exp((t-s)c(x))-1
\]
gives
\[
l(t,x)=\frac{F(t,x)-F(s,x)}{t-s}.
\]
At \(t=s\), \(\operatorname{dslope}(\exp,0)(0)=1\), so
\(l(s,x)=c(x)F(s,x)\).
The same compact support works for every \(t\). The preceding
all-seminorm argument therefore supplies the required slope limit,
including its value at \(s=0\). The general complex divided-difference
and Schwartz differentiation libraries remain identified inputs.
[C05]

## 4. Exact Fourier derivative sign

The source's `clock_hat` states
\[
\operatorname{clock}(y)(\operatorname{hat}g)
=
-\operatorname{hat}
 \bigl(x\longmapsto
       \langle\operatorname{dawn}y,x\rangle_{\mathbb R}g(x)\bigr).
\]
Directly with the source convention,
\[
\begin{aligned}
\partial_{\operatorname{dawn}y}(\operatorname{hat}g)(p)
&=
-i\int
 \langle\operatorname{dawn}y,x\rangle_{\mathbb R}
 \exp(-i\langle x,p\rangle_{\mathbb R})g(x)\,dx,\\
-i\,\partial_{\operatorname{dawn}y}(\operatorname{hat}g)(p)
&=
(-i)(-i)
 \int\langle\operatorname{dawn}y,x\rangle_{\mathbb R}
 \exp(-i\langle x,p\rangle_{\mathbb R})g(x)\,dx\\
&=
-\operatorname{hat}
 \bigl(x\longmapsto
       \langle\operatorname{dawn}y,x\rangle_{\mathbb R}g(x)\bigr)(p).
\end{aligned}
\]
In the source proof, the derivative of Mathlib's Fourier transform
has its \(2\pi\) factor canceled by the exact derivative of
`collapse`. The calculation uses \((-i)^2=-1\). [C05] [Tests]

## 5. The absolute-frequency identity on one full test

Use the source's names from `C05.answer`:
\[
\begin{aligned}
d&=\operatorname{dawn}y,\qquad y\in\operatorname{east}n,\\
K(t)&=\operatorname{lifts}(t d,f,hf),\\
k(t)&=\operatorname{hat}(K(t)),\\
A(t)&=F.\operatorname{psi}(v,t y,k(t)).
\end{aligned}
\]
The preceding all-seminorm derivative and exact Fourier sign give
\[
\frac{d}{dt}k(t)
=
-\operatorname{clock}(y)k(t)
\]
in the full Schwartz topology.

For \(s>0\), all sufficiently nearby positive \(t\) have \(t y\)
strict. The complete divided difference of \(A\) is
\[
\begin{aligned}
\frac{A(t)-A(s)}{t-s}
={}&
F.\operatorname{psi}
 \left(v,t y,\frac{k(t)-k(s)}{t-s}\right)\\
&+
\frac{F.\operatorname{psi}(v,t y,k(s))
      -F.\operatorname{psi}(v,s y,k(s))}{t-s}.
\end{aligned}
\]
C05's variable-test convergence controls the first term.
`F.Lines` controls the second. Their limits are
\[
-F.\operatorname{psi}
  (v,s y,\operatorname{clock}(y)k(s))
+
F.\operatorname{psi}
  (v,s y,\operatorname{clock}(y)k(s))
=0.
\]
Thus \(A'(s)=0\) for every \(s>0\), and the original convex-interval
argument gives \(A(t)=A(1)\) throughout \((0,\infty)\).

At zero, \(K(0)=f\) and \(k(0)=\operatorname{hat}f\).
`F.NonTangentialFree W` gives the tested boundary along \(t y\);
C05's variable-test convergence allows the simultaneous \(k(t)\).
Consequently
\[
\lim_{t\downarrow0}A(t)
=
W.W\,n\,v(\operatorname{hat}f).
\]
Comparing this with the constant value \(A(1)\) proves exactly
\[
\boxed{
\operatorname{Distn.fourier}(W.W\,n\,v)(f)
=
F.\operatorname{psi}
\left(v,y,\operatorname{hat}
  (\operatorname{lifts}(\operatorname{dawn}y,f,hf))\right).
}
\]
This is `F.during W`. It is an identity on every compactly supported
joint test in all absolute momentum variables. The same \(W\) is
retained. No individual-insertion transform is substituted. [C05] [Sol]

## 6. Exact decay of the exponentially weighted test

C06's `lift_falls` assumes
\[
\langle u,x\rangle_{\mathbb R}\le-1
\qquad(x\in\operatorname{tsupport}f).
\]
The original continuous linear functional `L` is
\(L(x)=\langle u,x\rangle_{\mathbb R}\).
For \(t\ge0\),
\[
tL(x)\le-t,\qquad
\|tL\|=t\|L\|.
\]
The full derivative estimate for the exponential is
\[
\left\|
\operatorname{iteratedFDeriv}_{\mathbb R}^{\,l}
 (\exp\circ(tL))(x)
\right\|
\le e^{-t}(t\|L\|)^l
\quad(x\in\operatorname{tsupport}f).
\]
Leibniz's formula for the full multilinear derivative gives, for every
\(i,j\),
\[
\boxed{
\operatorname{Probe.size}\,i\,j\,
   (\operatorname{lifts}(t u,f,hf))
\le
\sum_{l=0}^{j}
 \binom jl e^{-t}(t\|L\|)^l
 \operatorname{Probe.size}\,i\,(j-l)\,f.
}
\]
At points outside the closed support, all derivatives of the entire
lifted test vanish on a neighborhood. Therefore the same inequality
holds globally. Every term on the finite right-hand side tends to zero,
since \(t^l e^{-t}\to0\) for each fixed integer \(l\).
This proves convergence to zero in every Schwartz seminorm, rather
than merely pointwise convergence of a test. [C06]

## 7. Vanishing on a separating patch with a fixed strict offset

Let \(y\in\operatorname{sunrise}n\). It may have equal heights.
C06 tests a compactly supported \(f\) in the open patch
\[
\left\{x:
 \langle\operatorname{dawn}y,x\rangle_{\mathbb R}<-1\right\}.
\]
The source's fixed offset and ray are
\[
z=\operatorname{rate}n,\qquad
Y(t)=t y+z .
\]
For all \(t\ge0\), every increasing pair of heights in \(Y(t)\)
has gap at least one. Thus \(Y(t)\in\operatorname{east}n\),
including the vacuous arities zero and one.

The lifted test factors exactly:
\[
\begin{aligned}
&\operatorname{lifts}(\operatorname{dawn}Y(t),f,hf)(x)\\
&\quad =
e^{t\langle\operatorname{dawn}y,x\rangle}
 e^{\langle\operatorname{dawn}z,x\rangle}f(x).
\end{aligned}
\]
The second factor times \(f\) is one fixed compactly supported test.
Section 6 therefore proves that this entire lifted test tends to
zero in Schwartz topology.

`Probe.hat` is continuous. The original `weight` is also continuous.
C06's `patch` applies the exact identity of Section 5 and `beam`
with \(k=1\):
\[
\begin{aligned}
\left|\operatorname{Distn.fourier}(W.W\,n\,v)(f)\right|
&=
\left|F.\operatorname{psi}
  \left(v,Y(t),
    \operatorname{hat}
     (\operatorname{lifts}(\operatorname{dawn}Y(t),f,hf))
  \right)\right|\\
&\le
C\,\operatorname{weight}
 \left(
 \operatorname{hat}
  (\operatorname{lifts}(\operatorname{dawn}Y(t),f,hf))
 \right)
\longrightarrow0 .
\end{aligned}
\]
The left-hand side is independent of \(t\); hence it is exactly zero.
The fixed offset gives a constant gap bound before \(t\) varies.
No ratio condition on the original weakly ordered heights is used.
[C06] [Ridge]

## 8. Support-preserving passage from compact tests to Schwartz tests

The support argument does not assume compact tests are dense with
the required support condition. `Shift.Cut` proves it.

The original `stall` is a smooth bump equal to one on the unit
closed ball and supported in the closed ball of radius two.
`keeper k` evaluates it at \(x/(k+1)\).
The original operation `cap k f` is multiplication by this bump, so
\[
\begin{gathered}
\operatorname{tsupport}(\operatorname{cap}k\,f)
\subseteq \operatorname{tsupport}f,\\
\operatorname{cap}k\,f\text{ has compact support},\\
\operatorname{cap}k\,f=f
\quad\text{on }\{\|x\|<k+1\}.
\end{gathered}
\]
Its complete derivatives obey
\[
\operatorname{size}\,i\,j\,(\operatorname{cap}k\,f)
\le
\sum_{l=0}^{j}
 \binom jl\,
 \operatorname{size}\,0\,l\,(\operatorname{tint}\operatorname{stall})
 \operatorname{size}\,i\,(j-l)\,f .
\]
The bound is independent of \(k\): the dilation has operator norm
at most one, and the original `via` estimate controls the full
composed derivative. [Cut] [Product]

For fixed \(i,j\), the source's exact tail constant in
`persistent` is
\[
C=
\operatorname{size}\,(i+1)\,j\,f
+
\sum_{l=0}^{j}
 \binom jl\,
 \operatorname{size}\,0\,l\,(\operatorname{tint}\operatorname{stall})
 \operatorname{size}\,(i+1)\,(j-l)\,f.
\]
On \(\|x\|<k+1\), every derivative of
\(\operatorname{cap}k\,f-f\) vanishes.
On the complement, the extra power of \(\|x\|\) gives
\[
\|x\|^i
 \left\|
 \operatorname{iteratedFDeriv}_{\mathbb R}^{\,j}
   (\operatorname{cap}k\,f-f)(x)
 \right\|
\le \frac{C}{k+1}.
\]
This tends to zero for every \(i,j\). Therefore
\(\operatorname{cap}k\,f\to f\) in the complete Schwartz topology
while preserving the original support condition.

Continuity of a distribution now gives `Distn.from_compact`:
vanishing on all such compact tests is equivalent to vanishing
on all Schwartz tests with closed support in the same set.

The source then proves `general_open`. Given a compact test
supported in an open set disjoint from the distribution support,
cover its compact support by finitely many balls on which the
distribution vanishes. At each ball, subtract multiplication by
the source's inner-one bump. The remainder has support outside
that smaller ball and within the original test support.
Finite induction removes the whole cover. Together with the
support-preserving cutoff limit, this proves
\[
\operatorname{IsVanishingOn}(F,s)
\quad\Longleftrightarrow\quad
s\cap\operatorname{dsupport}F=\varnothing
\qquad(s\text{ open}).
\]
For a closed set \(M\), `Distn.due` gives
\[
\operatorname{dsupport}F\subseteq M
\quad\Longleftrightarrow\quad
\operatorname{IsVanishingOn}(F,M^{\mathrm c}).
\]
The general definition of distribution support and the smooth bump
library remain native library inputs. [Cut]

## 9. Every monotone-height half-space, with its exact margin

The source's closed set is
\[
\operatorname{half}n
=
\bigcap_{y\in\operatorname{sunrise}n}
 \left\{p:
 0\le\langle\operatorname{dawn}y,p\rangle_{\mathbb R}\right\}.
\]
Suppose \(p\) were in the support but violated one of these
inequalities. C06 chooses exactly
\[
t=
\frac{2}{-\langle\operatorname{dawn}y,p\rangle_{\mathbb R}}>0 .
\]
Then \(t y\) is still weakly ordered, and
\[
\langle\operatorname{dawn}(t y),p\rangle_{\mathbb R}
=t\langle\operatorname{dawn}y,p\rangle_{\mathbb R}
=-2<-1 .
\]
Thus \(p\) belongs to an open separating patch on which Section 7
proved distributional vanishing. Section 8 contradicts its membership
in the distribution support. Hence
\[
\operatorname{dsupport}
 \bigl(\operatorname{Distn.fourier}(W.W\,n\,v)\bigr)
\subseteq\operatorname{half}n
\]
for every complete word \(v\). This is precisely `W.cone_tests`.
[C06] [Closing]

## 10. Exact transport of Fourier support under the original Lorentz group

The source's `Lorentz` consists of invertible real spacetime maps
with determinant one that preserve the Minkowski quadratic form and
the closed forward cone. The source uses the Euclidean pairing for
position and frequency, so its `Lorentz.dual r` is the inverse
transpose of the full spacetime action. It obeys
\[
\langle r x,(\operatorname{dual}r)p\rangle_{\mathbb R}
=
\langle x,p\rangle_{\mathbb R},
\qquad
\operatorname{dual}(\operatorname{dual}r)=r .
\]
These are `dual_sent` and `dual_involution`; `dual_adjoint`
identifies the same dual action as the inverse transpose. They follow
from the source's metric reversal and polarization identity. [Lorentz]

`togetherL r n` applies that original spacetime map to every word
position. Its determinant normalization preserves the complete
joint Lebesgue measure. With `along e f = f\circ e`,
`Closing.turns` proves
\[
\operatorname{hat}
 \left(
 \operatorname{along}
  (\operatorname{togetherL}(\operatorname{dual}r)n)^{-1} f
 \right)
=
\operatorname{along}
 (\operatorname{togetherL}r n)^{-1}
 (\operatorname{hat}f).
\]
This is an ordinary measure-preserving change in the whole Fourier
integral, using the displayed Euclidean dual-pairing identity.
There is no missing determinant or reversal of the time-frequency
sign. [Closing] [Poincare]

The source's `Urs.rotation` supplies the full joint covariance
\[
W.W\,n\,
 \bigl(i\mapsto K.\operatorname{rail}r(v(i))\bigr)
 \left(
  \operatorname{along}
   (\operatorname{togetherL}r n)^{-1}f
 \right)
=
W.W\,n\,v(f).
\]
All labels transform together by the original `K.rail`.

For fixed \(r\), `tents` uses the original names
\[
A=\operatorname{togetherL}(\operatorname{dual}r)n,\qquad
z=\operatorname{along}A^{-1}t,\qquad
q(j)=K.\operatorname{rail}r(p(j)).
\]
If the complete test \(t\) is supported outside \(A^{-1}(\operatorname{half}n)\),
then the entire transported test \(z\) is supported outside
\(\operatorname{half}n\). Section 9 applies to the full transformed
word \(q\), so
\[
\operatorname{Distn.fourier}(W.W\,n\,q)(z)=0 .
\]
The Fourier transport identity and covariance identify this value with
\(\operatorname{Distn.fourier}(W.W\,n\,p)(t)\).
The closed-set support criterion from Section 8 therefore proves
\[
\operatorname{dsupport}
 \bigl(\operatorname{Distn.fourier}(W.W\,n\,p)\bigr)
\subseteq
A^{-1}(\operatorname{half}n).
\]
Intersecting over every \(r:\operatorname{Lorentz}\) gives the
source's complete set
\[
\boxed{
\operatorname{coneM}n
=
\bigcap_{r:\operatorname{Lorentz}}
 (\operatorname{togetherL}(\operatorname{dual}r)n)^{-1}
   (\operatorname{half}n).
}
\]
The proof uses `Urs.rotation`. The separate `Urs.translation`
field is not used in `tents`. The required all-label half-space
statement is essential, since it is applied to each transformed
word \(q\). [Closing]

## 11. Why the transported half-spaces give exactly the forward cone

The original spacetime cone is
\[
\operatorname{cone}
=
\{x:\|\operatorname{spatial}x\|
       \le \operatorname{time}x\}.
\]
`Lorentz.from_half` proves
\[
x\in\operatorname{cone}
\quad\Longleftrightarrow\quad
\forall r:\operatorname{Lorentz},\
0\le\operatorname{time}((\operatorname{dual}r)x).
\]

For the nontrivial direction, the identity transformation first gives
\(\operatorname{time}x\ge0\).
Suppose instead that
\[
T=\|\operatorname{spatial}x\|>\operatorname{time}x .
\]
These are the original `from_half` names. Then \(T>0\), and
the source chooses
\[
u=T^{-1}\operatorname{spatial}x,\qquad
\|u\|=1,\qquad
\frac{\operatorname{time}x}{T}<s<1,\qquad
t=\operatorname{artanh}s .
\]
Since \(0\le\operatorname{time}x/T<s\), one has \(0<s<1\).
The exact identities are
\[
\langle\operatorname{spatial}x,u\rangle=T,\qquad
\sinh t=s\cosh t,\qquad \cosh t>0 .
\]
The source's boost has the positive-rapidity convention
\[
\operatorname{time}(u.\operatorname{boost}(r)x)
=
\cosh r\,\operatorname{time}x
+\sinh r\,\langle\operatorname{spatial}x,u\rangle.
\]
At rapidity \(-t\), it gives
\[
\begin{aligned}
\operatorname{time}(u.\operatorname{boost}(-t)x)
&=\cosh t\,\operatorname{time}x-\sinh t\,T\\
&=\cosh t\,(\operatorname{time}x-sT)<0,
\end{aligned}
\]
contradicting the half-space hypothesis for the dual of that boost.
[Boost]

The boost used here is constructed on the same original group.
The source's two full linear operators act by
\[
\begin{aligned}
u.\operatorname{crossT}(x)
&=\operatorname{time}(x)\operatorname{position}(u,0)
 +\langle\operatorname{spatial}x,u\rangle_{\mathbb R}
      \operatorname{basis}(\operatorname{timeAxis}),\\
u.\operatorname{scalesT}(x)
&=\operatorname{time}(x)\operatorname{basis}(\operatorname{timeAxis})
 +\langle\operatorname{spatial}x,u\rangle_{\mathbb R}
      \operatorname{position}(u,0).
\end{aligned}
\]
Here `position(u,0)` places the whole spatial vector at time zero;
`basis timeAxis` is the original unit time vector.
The full boost operator is
\[
u.\operatorname{shift}(r)
=
1+\sinh r\,u.\operatorname{crossT}
  +(\cosh r-1)\,u.\operatorname{scalesT}.
\]
`adds` proves the exact group law, and rapidity \(-r\) gives its
inverse. The full Minkowski form is invariant by
\(\cosh^2r-\sinh^2r=1\).
Conjugacy to the inverse gives the square of the determinant equal
to one; the half-rapidity square makes the determinant nonnegative,
hence exactly one.
Finally
\[
|\sinh r|\le\cosh r,\qquad
|\langle\operatorname{spatial}x,u\rangle|
\le\|\operatorname{spatial}x\|
\]
prove preservation of the forward cone, in both directions using
the inverse. Thus the separating boost really lies in the
original `Lorentz` type. No larger group is assumed. [Boost]

## 12. Complete suffix momenta and total momentum

The source's suffix momentum retains every term:
\[
\operatorname{suffixP}(p,j)
=
\sum_{\substack{k:\operatorname{Fin}n\\j\le k.\mathrm{val}}}p(k).
\]
It is zero for \(j\ge n\), and it commutes with every full
Lorentz action:
\[
\operatorname{suffixP}
 (\operatorname{togetherL}r n\,p,j)
=
r\,\operatorname{suffixP}(p,j).
\]
[Closing]

For \(p\in\operatorname{half}n\), choose the native weakly
increasing step height that is zero before \(j\) and one from \(j\)
onwards. The defining pairing gives
\[
0\le
\sum_{j\le k.\mathrm{val}}\operatorname{time}(p(k))
=
\operatorname{time}(\operatorname{suffixP}(p,j)).
\]
For \(p\in\operatorname{coneM}n\), apply this after every dual
Lorentz map. Section 11 then gives, for every \(j\),
\[
\operatorname{suffixP}(p,j)\in\operatorname{cone}.
\]

The constant height \(-1\) is also weakly increasing.
It gives
\[
-\operatorname{time}(\operatorname{suffixP}(p,0))\ge0.
\]
Together with the \(j=0\) step height,
\[
\operatorname{time}(\operatorname{suffixP}(p,0))=0 .
\]
The same suffix lies in the forward cone, so
\[
0\le
\|\operatorname{spatial}(\operatorname{suffixP}(p,0))\|
\le
\operatorname{time}(\operatorname{suffixP}(p,0))
=0 .
\]
Its whole spatial vector and time both vanish. Consequently
\[
\boxed{\operatorname{suffixP}(p,0)=\sum_k p(k)=0.}
\]
This is the original `total` proof. [Closing]

For completeness, the exact converse follows by the finite telescoping
calculation in the same native notation. For \(n\ge1\),
\[
\begin{aligned}
\sum_{k=0}^{n-1} y(k)\operatorname{time}(p(k))
={}&
y(0)\operatorname{time}(\operatorname{suffixP}(p,0))\\
&+
\sum_{j=1}^{n-1}
 (y(j)-y(j-1))
 \operatorname{time}(\operatorname{suffixP}(p,j)).
\end{aligned}
\]
Indeed, the coefficient of \(\operatorname{time}(p(k))\) on
the right is
\[
y(0)+\sum_{j=1}^{k}(y(j)-y(j-1))=y(k).
\]
If the total momentum is zero and every suffix is in the forward
cone, this expression is nonnegative for every weakly increasing
\(y\), after every dual Lorentz map as well.
For \(n=0\), all sums vanish. Thus the original set has the exact
description
\[
\boxed{
p\in\operatorname{coneM}n
\quad\Longleftrightarrow\quad
\operatorname{suffixP}(p,0)=0
\ \land\
\forall j,\ 
\|\operatorname{spatial}(\operatorname{suffixP}(p,j))\|
\le
\operatorname{time}(\operatorname{suffixP}(p,j)).
}
\]
The forward implication is the literal source chain
`present → see_half → sees → low → total`.
The converse displayed here is the explicit finite telescoping
calculation, not a claim of an additional Lean theorem.

At arity one, the single complete momentum is zero.
At arity two, the result is exactly
\[
p(0)+p(1)=0,\qquad p(1)\in\operatorname{cone}.
\]
The source's Fourier convention therefore fixes the suffix
orientation. No field component has been selected.

## 13. Actual assembly and remaining boundary

`Integrated.reconstructionArcs` binds `cE` to C05 and `cF`
to C06. In `Stage.illuminated`, the same original `Rhythm`
and boundary \(W\) first receive the full covariance supplied by
C07–C09, then the `during` identity from C05 and the
`cone_tests` support from C06. These three records form one
`Show.Lights` witness.

`Stage.spectra` applies `Closing.tents` to precisely
`Lights.rotates` and `Lights.braces`. Its result is
\[
\forall n\,v,\qquad
\operatorname{dsupport}
 \bigl(\operatorname{Distn.fourier}(W.W\,n\,v)\bigr)
\subseteq\operatorname{coneM}n,
\]
the actual `Bid.cones W` contract used by the later full-tube
construction. The boundary distribution is not exchanged for a new
witness. [Integrated] [Stage] [Theatre] [Tar]

The original C01–C04 strict-time and joint-boundary inputs have their
separate reviewed derivation. C07–C09 full covariance, the spin
representation, the later full-tube/locality/field-domain producers,
and the underlying standard Fourier, smooth bump, distribution and
differentiation libraries remain explicit inputs or later obligations.
This unit does not establish a positive spectral gap: the set proved
here is the closed forward cone and includes its boundary and zero.

The source registry checks whole-file identity, exact declaration
locations and declared reference endpoints. It does not elaborate Lean
or certify semantic dependency edges. No extra Lean command is part of
this unit, and the original full replay retains its separate status.

## Pinned source links

[Tests]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Distribution/Tests.lean
[Product]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Distribution/Product.lean
[Contour]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Boundary/Contour.lean
[Ridge]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Ridge.lean
[Osc]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Osc.lean
[Sol]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Sol.lean
[C05]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/C05.lean
[C06]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/C06.lean
[SparkLimit]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Spark/Limit.lean
[Cut]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Cut.lean
[Closing]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Closing.lean
[Geometry]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Mink/Geometry.lean
[Lorentz]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Mink/Lorentz.lean
[Boost]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Mink/Boost.lean
[Poincare]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Mink/Poincare.lean
[Integrated]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integrated.lean
[Stage]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/BOUNDARY/Stage.lean
[Theatre]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Theatre.lean
[Tar]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Tar.lean

