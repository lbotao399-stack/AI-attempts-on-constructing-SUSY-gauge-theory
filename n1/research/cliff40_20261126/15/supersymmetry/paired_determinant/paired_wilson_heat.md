# Paired gauge, ghost and Majorana heat traces

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`determinant_curvature` agent. 25 November 2026, America/Los_Angeles.
Issue [149][issue], Cliff40-15, Wilson–Majorana; a bounded contribution
to unchanged C15. Input main:
`aac65b7e7e20d09d761487254c62fb962c06301c`.

**Proved here:** the full Gaussian multiplicity cancellation, an
all-momentum Wilson remainder with one extra heat-time power, and a
finite-torus thermal remainder and temporal-holonomy Hessian bound
uniform in the continuum cutoff. Every vector, ghost, spin, color
and zero mode remains.

**Open:** an interacting compact one-step supplier, full source
bounds on its common domain, and the physical mass trajectory.
Flat backgrounds are an explicit evaluation family, not a restriction
of the physical integral.

## 1. Source conventions and the full compact operator identity

Use the action, generators \(T_a=-i\sigma_a/2\), real adjoint shifts
\(T_\mu\), thermal signs, and original Wilson matrix of
[current_and_ward.md, equations (1), (2), (9)][current].
The full spin algebra and Berezin orientation are [N15,
Lemmas 1.1–1.2][spin]. Preserve the free symbols of
[the original Wilson one-loop mass calculation][mass]:
\[
\widehat k_\mu=2\sin(k_\mu/2),\quad
W(k)=\sum_\mu(1-\cos k_\mu)=\widehat k^2/2,\quad
F(k)=\sum_\mu\sin^2 k_\mu+W(k)^2.                       \tag{1}
\]
The scalar identity in (5) is inherited from that calculation.
Its later auxiliary scalar restriction is not used here.

For arbitrary compact links, let
\(\nabla_\mu^c=(T_\mu-T_\mu^\dagger)/2\) and
\(W=\sum_\mu[1-(T_\mu+T_\mu^\dagger)/2]\), precisely the
source's central derivative and full Wilson term. Then
\[
D_W(m)=m+W+\sum_\mu\gamma_\mu\nabla_\mu^c,               \tag{2}
\]
and, on the entire site-color-spin space,
\[
\begin{aligned}
D_W(m)^\dagger D_W(m)={}&m^2+2(m+1)W\\
&+\sum_{\mu<\nu}
 \left\{1-\frac{T_\mu+T_\mu^\dagger}{2},
             1-\frac{T_\nu+T_\nu^\dagger}{2}\right\}\\
&-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu
                   [\nabla_\mu^c,\nabla_\nu^c]
 +\sum_\mu\gamma_\mu[W,\nabla_\mu^c].                  \tag{3}
\end{aligned}
\]
Here \(\{A,B\}=AB+BA\), \([A,B]=AB-BA\). No ordered factors
in (3) have been commuted. Expand
\((m+W-\sum\gamma_\mu\nabla_\mu^c)
 (m+W+\sum\gamma_\mu\nabla_\mu^c)\) and use
\[
-(\nabla_\mu^c)^2
=2\left(1-\frac{T_\mu+T_\mu^\dagger}{2}\right)
 -\left(1-\frac{T_\mu+T_\mu^\dagger}{2}\right)^2,        \tag{4}
\]
which requires only \(T_\mu^\dagger T_\mu=I\).
Thus (3) holds at every compact field with its original signs.
The last two sums are retained curvature and Wilson commutator
terms. Their full spin traces vanish, but traces of their products
generally do not vanish.

## 2. The complete flat pairing and a sharp Wilson remainder

Take constant commuting links \(U_{x,\mu}=\exp(\theta_\mu T_3)\)
on a rectangular torus with periods \(N_\mu\) and volume
\(V=\prod_\mu N_\mu\). The three adjoint eigenvalues are
\(1,e^{i\theta_\mu},e^{-i\theta_\mu}\). The labels \(q=0,1,-1\)
below enumerate every color. Periodic momenta are
\(k_\mu=2\pi n_\mu/N_\mu\), \(0\le n_\mu<N_\mu\); the thermal
fermion grid adds \(\pi/N_0\) to \(k_0\). Every momentum is retained.
These bounds include the original \(N^4\) prescription
\(3\mid N,\ N\ge6\); allowing rectangular periods only states
the wider domain of the same free-operator calculation.

At these flat links, the complete Wilson gauge quadratic operator
with its Feynman gauge term is \(2W\otimes I_4\); the complex ghost
operator is \(2W\). Indeed, adding the squared covariant divergence
to the full plaquette curl form cancels its two longitudinal
products and leaves \(2W\delta_{\mu\nu}\), because the flat
parallel transports commute. All four vector coordinates remain.
The holonomy-independent normalization from the Gaussian gauge
rescaling remains in the original partition; the determinants
below refer to these kinetic operators.

The full free spinor matrix satisfies
\[
\begin{aligned}
D_W(m;k)^\dagger D_W(m;k)
  &=[F(k)+m\widehat k^2+m^2]I_4,\\
F(k)-\widehat k^2
  &=2\sum_{\mu<\nu}(1-\cos k_\mu)(1-\cos k_\nu).         \tag{5}
\end{aligned}
\]
The Majorana normal square has logarithmic weight \(-1/4\).
The common orbital coefficient is exactly
\[
\frac12\cdot4-1-\frac14\cdot4=0.                       \tag{6}
\]
The middle weight is one complete complex ghost pair per color.
Using the Dirac weight would not give (6).

For matched periodic signs and \(m=0\), the full paired heat trace
per site is
\[
\begin{aligned}
&\frac1V\left[
 \frac12\operatorname{Tr}_{\rm vector,color}
                  e^{-t(2W)\otimes I_4}
 -\operatorname{Tr}_{\rm color}e^{-t2W}
 -\frac14\operatorname{Tr}_{\rm spin,color}
                  e^{-tD_W(0)^\dagger D_W(0)}\right]\\
&=\frac1V\sum_{q=0,\pm1}\sum_k
 [e^{-t\widehat{(k+q\theta)}^2}-e^{-tF(k+q\theta)}],
 \qquad t>0.                                         \tag{7}
\end{aligned}
\]
This is the supersymmetric multiplicity cancellation before
taking absolute values, on the full twelve-dimensional vector-color
and twelve-dimensional spin-color spaces per site.

With the inherited \(u_\mu=1-\cos k_\mu\), the sharp inequality is
\[
0\le F-\widehat k^2,\qquad
\frac3{16}(\widehat k^2)^2-(F-\widehat k^2)
 =\frac14\sum_{\mu<\nu}(u_\mu-u_\nu)^2\ge0.             \tag{8}
\]
Equality in the upper bound holds whenever all four \(u_\mu\)
are equal, including the corner \(k_\mu=\pi\). Hence, for every
momentum, with its continuous value at zero,
\[
0\le e^{-t\widehat k^2}-e^{-tF(k)}
 \le\frac3{16}t(\widehat k^2)^2e^{-t\widehat k^2}.       \tag{9}
\]
There is no momentum expansion in (8) or (9).

For a common positive spectral regularizer \(\varepsilon\), the
relative logarithm is
\[
\frac1V\sum_{q,k}
 \log\frac{\widehat{(k+q\theta)}^2+\varepsilon}
               {F(k+q\theta)+\varepsilon}.            \tag{10}
\]
Its absolute value is at most \(9/2\) when \(N_\mu\ge2\):
use (8), \(\log(1+x)\le x\), and
\(V^{-1}\sum_k\widehat{(k+q\theta)}^2=8\).
A shared zero has relative value zero as
\(\varepsilon\downarrow0\). This is a common regularization of
full spectra, not removal of a zero. It is not an actual
normalized compact partition: the flat gauge Gaussian has zero
modes, while thermal fermions have different signs. Equation (7)
needs no regularizer.
The normal-square comparison also does not reconstruct a
Pfaffian phase from its modulus.

## 3. Full-power improvement and the physical cutoff

The complete infinite-volume color trace corresponding to (7) is
\[
3\int_{[-\pi,\pi]^4}\frac{d^4k}{(2\pi)^4}
       [e^{-t\widehat k^2}-e^{-tF(k)}].                \tag{11}
\]
Since \(4|k|^2/\pi^2\le\widehat k^2\le|k|^2\),
\[
\begin{aligned}
0\le(11)
&\le\frac9{16}t\int_{\mathbb R^4}
 \frac{d^4k}{(2\pi)^4}|k|^4e^{-4t|k|^2/\pi^2}\\
&=\frac{27\pi^6}{32768t^3}.                            \tag{12}
\end{aligned}
\]
The separate free heat densities have order \(t^{-2}\);
the paired remainder has the explicit \(t^{-3}\) bound.
Its leading coefficient is fixed:
\[
\lim_{t\to\infty}t^3(11)=\frac9{64\pi^2}.              \tag{13}
\]
To prove (13), set \(k=p/\sqrt t\).
Then \(t\widehat{(p/\sqrt t)}^2\to|p|^2\) and
\(t^2[F(p/\sqrt t)-\widehat{(p/\sqrt t)}^2]
\to\frac12\sum_{\mu<\nu}p_\mu^2p_\nu^2\).
Equation (9) supplies an integrable dominating function. Each
distinct-axis Gaussian moment is \(1/(64\pi^2)\) under
\(e^{-|p|^2}d^4p/(2\pi)^4\); the six pairs and three colors
give (13).

For physical spacing \(a>0\) and physical heat time \(t>0\),
density per physical four-volume is \(a^{-4}\) times lattice
density at \(t/a^2\). Therefore
\[
0\le a^{-4}(11)\big|_{t\mapsto t/a^2}
 \le\frac{27\pi^6a^2}{32768t^3}.                      \tag{14}
\]
This is an actual \(a^2\) remainder in the stated flat
infinite-volume family.

The following finite-torus version is uniform in all flat
holonomies. For every real shift and \(s>0\),
\[
\frac1N\sum_{n=0}^{N-1}
 e^{-4s\sin^2((2\pi n/N+\theta)/2)}
 \le\frac1N+\frac{\sqrt\pi}{4\sqrt s}.                 \tag{15}
\]
Reduce to \([-\pi,\pi]\), use the quadratic lower bound for
\(4\sin^2(x/2)\), and extend to the entire shifted integer
Gaussian grid. Its sum is at most its largest term plus its
integral: choose the closest grid point to zero, retain that
one value, and bound every remaining value by the integral
on its unit interval toward the retained point. Those
intervals partition the real line, and the Gaussian is at
least the endpoint value throughout each interval. The
retained value is at most one. Restoring the grid spacing
gives exactly (15).
As \(x^2e^{-tx}\le16e^{-2}t^{-2}e^{-tx/2}\),
\[
0\le(7)\le\frac9{e^2t}
 \prod_{\mu=0}^3\left(\frac1{N_\mu}
                 +\frac{\sqrt{2\pi}}{4\sqrt t}\right). \tag{16}
\]
Every zero mode remains in this sum.
With \(L_\mu=aN_\mu\), the corresponding density per physical
four-volume has the uniform finite-volume bound
\[
0\le a^{-4}(7)\big|_{t\mapsto t/a^2}
\le\frac{9a^2}{e^2t}
 \prod_{\mu=0}^3\left(\frac1{L_\mu}
                 +\frac{\sqrt{2\pi}}{4\sqrt t}\right).
                                                               \tag{16a}
\]
All four flat holonomies may depend on \(a\); the bound remains
the same because (15) is uniform in every shift.
Taking all \(N_\mu\) to infinity in (16) proves the stronger
version of (12),
\[
0\le(11)\le\frac{9\pi^2}{64e^2t^3}.                  \tag{16b}
\]
Thus (14) also holds with numerator
\(9\pi^2a^2/(64e^2)\). Both displayed bounds are valid.

## 4. The relevant mass defect

The physical mass window remains \(I=[-1/2592,1/2592]\);
(9) was at \(m=0\). For every real \(|m|<1\),
\[
|e^{-t[F(k)+m\widehat k^2+m^2]}-e^{-tF(k)}|
 \le t(|m|\widehat k^2+m^2)
                    e^{-t(1-|m|)\widehat k^2}.        \tag{17}
\]
Integrate the exponential derivative between its two arguments.
Their minimum is at least \((1-|m|)\widehat k^2\), by (5).
The complete infinite-volume color sum is bounded by
\[
\frac{3\pi^4|m|}{512(1-|m|)^3t^2}
+\frac{3\pi^2m^2}{256(1-|m|)^2t}.                     \tag{18}
\]
Both constants follow from four-dimensional Gaussian integrals.
For \(m=a m_{\rm physical}\), rescaling as in (14) changes the
numerators to \(3\pi^4a|m_{\rm physical}|\) and
\(3\pi^2m_{\rm physical}^2\), with denominators
\(512(1-a|m_{\rm physical}|)^3t^2\) and
\(256(1-a|m_{\rm physical}|)^2t\).
Thus the soft mass cost is retained. This does not tune the
interacting critical mass.

## 5. Thermal winding at finite volume and arbitrary flat holonomy

The actual thermal paired trace equals (7) plus the periodic
fermion trace minus its antiperiodic counterpart, with the same
Majorana weight. We now bound that difference without identifying
the finite grids by an infinite-volume shift.

For every \(m>-1\), the full flat normal symbol is
\[
\begin{aligned}
F(k)+m\widehat k^2+m^2
={}&m^2+8m+20-(8+2m)\sum_\mu\cos k_\mu\\
&+2\sum_{\mu<\nu}\cos k_\mu\cos k_\nu .                \tag{19}
\end{aligned}
\]
Its dependence on \(\cos k_0\) is linear, with coefficient in
\([-(14+2m),-(2+2m)]\). Consequently, for real \(k\), \(\rho>0\),
\[
\begin{aligned}
\operatorname{Re}[F(k+i\rho e_0)
       +m\widehat{(k+i\rho e_0)}^2+m^2]
\ge(1+m)\widehat k^2+m^2
           -(14+2m)(\cosh\rho-1).                    \tag{20}
\end{aligned}
\]
This follows directly from (19) and (5).

In this section \(h_{N,\theta}^{\rm P}(t;m)\) and
\(h_{N,\theta}^{\rm A}(t;m)\) denote exactly
\[
\frac1{4V}\operatorname{Tr}_{\rm spin,color}
                    e^{-tD_W(m)^\dagger D_W(m)}       \tag{21}
\]
with periodic and antiperiodic time, respectively, at the same
flat links. These names abbreviate the complete traces (21).
For these constant flat links, each normalized trace is also
its local diagonal trace at any site; moving the seam
conjugates the full operator and leaves this diagonal trace
unchanged.
For every \(\rho>0\),
\[
\begin{aligned}
|h_{N,\theta}^{\rm P}-h_{N,\theta}^{\rm A}|
\le{}&
12e^{-tm^2+t(14+2m)(\cosh\rho-1)}
       \frac{e^{-\rho N_0}}{1-e^{-2\rho N_0}}\\
&\cdot\frac{\sqrt\pi}{4\sqrt{t(1+m)}}
 \prod_{j=1}^3\left(\frac1{N_j}
          +\frac{\sqrt\pi}{4\sqrt{t(1+m)}}\right).
                                                               \tag{22}
\end{aligned}
\]
The bound is uniform in every \(\theta_\mu\).

**Proof.** Fourier-expand the entire periodic temporal function
in (19)'s heat exponential. The finite grid sum selects labels
\(wN_0\). Changing the time sign multiplies the selected term
by \((-1)^w\); only odd windings contribute to the difference.
For a positive Fourier label shift the contour by \(-i\rho\);
for a negative label shift by \(+i\rho\). Equation (20) bounds
the coefficient by
\[
e^{-tm^2+t(14+2m)(\cosh\rho-1)-\rho|w|N_0}
\frac{\sqrt\pi}{4\sqrt{t(1+m)}}
\prod_{j=1}^3\left(\frac1{N_j}
            +\frac{\sqrt\pi}{4\sqrt{t(1+m)}}\right).   \tag{23}
\]
The continuous temporal integral gives its Gaussian factor;
the other factors are (15) on the three shifted finite grids.
The three colors, sign difference and winding orientations give
\(3\cdot2\cdot2=12\). Sum the exact positive-odd series
\(e^{-\rho N_0}/(1-e^{-2\rho N_0})\).
Absolute convergence justifies all interchanges. \(\square\)

An independent finite-path check keeps all winding terms.
At \(m=0\), \(F\)'s coefficients are \(20\) at zero,
\(-4\) at each of eight unit steps, and \(1/2\) at each of
twenty-four distinct-axis diagonal steps. Each step changes
time by at most one. Thus the complete periodic and
antiperiodic diagonal moments of \(F^n\) agree for \(n<N_0\).
The equality ceases at the first permitted winding in the replay.
The same word expansion gives
\[
|h_{N,\theta}^{\rm P}(t;0)-h_{N,\theta}^{\rm A}(t;0)|
 \le6e^{-20t}\sum_{n=N_0}^\infty\frac{(44t)^n}{n!}.    \tag{24}
\]
Equation (22) gives the stronger diffusive control.

## 6. Temporal-holonomy Hessian and physical units

Let \(\vartheta=N_0\theta_0\) be the total temporal holonomy
angle, with the spatial link angles fixed. The charged colors
carry \(e^{iw\vartheta},e^{-iw\vartheta}\) for winding \(w\);
the neutral color remains in (21). With \(z=e^{-\rho N_0}\),
the complete second derivative satisfies
\[
\begin{aligned}
|\partial_\vartheta^2
 (h_{N,\theta}^{\rm P}-h_{N,\theta}^{\rm A})|
\le{}&
8e^{-tm^2+t(14+2m)(\cosh\rho-1)}
       \frac{z(1+6z^2+z^4)}{(1-z^2)^3}\\
&\cdot\frac{\sqrt\pi}{4\sqrt{t(1+m)}}
 \prod_{j=1}^3\left(\frac1{N_j}
          +\frac{\sqrt\pi}{4\sqrt{t(1+m)}}\right).
                                                               \tag{25}
\end{aligned}
\]
Indeed \(\sum_{w\ge1,\ w\ {\rm odd}}w^2z^w
=z(1+6z^2+z^4)/(1-z^2)^3\). The first derivative has the
same prefactors with \(z(1+z^2)/(1-z^2)^2\).
The factor eight counts two charged colors, the sign difference
and both winding orientations. The derivative is along the full
constant temporal holonomy family at every angle; it is not a
bound for arbitrary nonflat link variations.

Set \(m=0\), \(L_\mu=aN_\mu\), and take physical \(t>0\).
Assume \(aL_0\le28t\), choose \(\rho=aL_0/(28t)\), and use
\(\cosh\rho-1\le\rho^2\) for \(0<\rho\le1\).
After replacing lattice time by \(t/a^2\), (22) gives
\[
\begin{aligned}
&a^{-4}|h_{N,\theta}^{\rm P}(t/a^2;0)
             -h_{N,\theta}^{\rm A}(t/a^2;0)|\\
&\le12\frac{\sqrt\pi}{4\sqrt t}
 \prod_{j=1}^3\left(\frac1{L_j}+\frac{\sqrt\pi}{4\sqrt t}\right)
 \frac{\exp[-L_0^2/(56t)]}{1-\exp[-L_0^2/(14t)]}.
                                                               \tag{26}
\end{aligned}
\]
The physical second derivative in (25) is bounded by
\[
\begin{aligned}
8\frac{\sqrt\pi}{4\sqrt t}
 \prod_{j=1}^3\left(\frac1{L_j}+\frac{\sqrt\pi}{4\sqrt t}\right)
\frac{\exp[-L_0^2/(56t)]
 [1+6\exp[-L_0^2/(14t)]+\exp[-L_0^2/(7t)]]}
 {[1-\exp[-L_0^2/(14t)]]^3}.                         \tag{27}
\end{aligned}
\]
All constants survive \(a\downarrow0\). These bounds price a
thermal effect that remains physical at fixed \(L_0\), and
vanishes at short physical heat time relative to \(L_0^2\)
or as \(L_0\to\infty\).

## 7. The curvature logarithm survives

This section uses a continuum background-field comparison only.
For a flat four-manifold, the connection-curvature and
endomorphism terms of the integrated Laplace-type heat
coefficient are
\((4\pi)^{-2}\operatorname{tr}
[\Omega_{\mu\nu}\Omega_{\mu\nu}/12+E^2/2]\):
[Vassilevich, equations (3.46), (3.49), (3.51), (4.28)][heat].
The total derivative integrates to zero on a torus. This
continuum formula is not substituted for the finite-spacing
Wilson gauge Hessian. The ensuing standard continuum
coefficient is an explicit normalization check, rather than
a new beta-function theorem.

Retain every curvature plane and all colors. In the imported
convention a Laplace-type operator is
\(-(\nabla^2+E)\). Its vector endomorphism is
\(2\operatorname{ad}F_{\mu\nu}\), and the normal square
of the anti-Hermitian covariant Dirac operator has
\(E=\frac12\gamma_\mu\gamma_\nu\operatorname{ad}F_{\mu\nu}\).
Full traces give
\[
\begin{aligned}
\operatorname{tr}_{\rm vector,color}E_{\rm vector}^2
 &=-4\sum_{\mu,\nu}\operatorname{tr}_{\rm color}
                              (\operatorname{ad}F_{\mu\nu})^2,\\
\operatorname{tr}_{\rm spin,color}E_{\rm spin}^2
 &=-2\sum_{\mu,\nu}\operatorname{tr}_{\rm color}
                              (\operatorname{ad}F_{\mu\nu})^2.
                                                               \tag{28}
\end{aligned}
\]
The Clifford trace retains the mixed plane products until their
exact contraction. No self-duality assumption is imposed.
In units of
\((4\pi)^{-2}\sum_{\mu,\nu}\operatorname{tr}_{\rm color}
(\operatorname{ad}F_{\mu\nu})^2\), the full weighted coefficients are:

| Field | Connection term | Endomorphism term | Sum |
|---|---:|---:|---:|
| Four-vector, \(1/2\) | \(1/6\) | \(-1\) | \(-5/6\) |
| Complex ghost, \(-1\) | \(-1/12\) | \(0\) | \(-1/12\) |
| Four-spin Majorana, \(-1/4\) | \(-1/12\) | \(1/4\) | \(1/6\) |
| Complete multiplet | \(0\) | \(-3/4\) | \(-3/4\) |

Supersymmetry cancels the connection contribution; the spin
curvature remains. Pure Yang–Mills is \(-11/12\), so the
ratio is \(9/11\). In the original \(\beta=4/g^2\) convention,
\[
\Delta\beta_{\rm YM}=-\frac{11}{3\pi^2}\log L,\quad
\Delta\beta_{\rm Majorana}=+\frac2{3\pi^2}\log L,\quad
\Delta\beta_{\mathcal N=1}=-\frac3{\pi^2}\log L.         \tag{29}
\]
For this conversion the adjoint color trace is
\(-2\sum_{\mu,\nu,a}(F_{\mu\nu}^a)^2\), the classical action
is \(\beta\sum_{\mu,\nu,a}(F_{\mu\nu}^a)^2/16\), and the
proper-time shell gives \(-2\log L\).
Equation (29) does not supply an interacting remainder.

## 8. Scope and the next supplier

There is an explicit multiscale use for (16b). Let the physical
fine spacing be \(a\), and integrate its paired proper-time
contribution over \(h^2\le t\le L^2h^2\), where \(L>1\).
This is an auxiliary spectral partition of the proper-time
integral. It is not the October blocking map or a theorem
identifying its calendar and coarse Jacobian with this partition.
The absolute density contribution, including \(dt/t\), is at most
\[
\int_{h^2}^{L^2h^2}\frac{dt}{t}
       \frac{9\pi^2a^2}{64e^2t^3}
=\frac{3\pi^2a^2}{64e^2h^6}(1-L^{-6}).              \tag{30}
\]
Multiplication by a cell's physical volume \(h^4\) gives
\[
\frac{3\pi^2}{64e^2}(1-L^{-6})(a/h)^2.
                                                               \tag{31}
\]
For \(h_k=aL^k\), the complete sum of these cell budgets is
\[
\frac{3\pi^2}{64e^2}\,
 \frac{1-L^{-6}}{1-L^{-2}};
\qquad L=3:\quad \frac{91\pi^2}{1728e^2}.             \tag{32}
\]
For a variable calendar \(h_{k+1}=L_kh_k\), \(h_0=a\),
\(L_k\ge3\), the same sum is at most
\(27\pi^2/(512e^2)\).
This is a summable budget for this paired flat heat contribution.
It has no small factor in the first shell \(h_0=a\).
It does not eliminate the fermionic/source Wilson defect of
order \(a\), or provide a curved interacting local norm.
The infinite-volume flat density is independent of constant
holonomy by translation of the Brillouin integral; it can
therefore contribute to a normalization term. Nonconstant
background derivatives and the complete source continuation
must be controlled in the actual curved norm to close a
renormalization step.

Pairing before absolute values gives a concrete advantage:
(6) removes the common orbital term, (14) pays the Wilson
remainder by \(a^2\), and (26)–(27) pay the thermal defect
with cutoff-independent constants. The next missing estimate
is a paired local heat or resolvent norm for the actual
noncommuting operators, including every term in (3), the
Wilson gauge Hessian's curvature terms, induced interactions,
and all transported original sources on one common domain.

The full generating functional, source family, cubic Ward
defect and normalization remain those of [the original
current source][current]. This packet computes a complete
Gaussian body contribution; it does not replace the functional
by its body or infer source-ratio control from (10).
The earlier [bare blocked winding theorem][oldthermal] applies
on every compact background with its actual blocked gap.
Here the exact flat Wilson symbol instead gives the stronger
diffusive and physical-cutoff bounds. Neither estimate
automatically supplies the other's hypotheses.
No C15 completion or scientific score change is requested.

## 9. Replay

Run `python3 -I -B verify_paired_wilson_heat.py --check`.
The exact verifier checks (3), (8), (28), the full \(4^4\)
periodic and four antiperiodic spectra and finite path moments,
the first nonzero winding and its temporal-holonomy derivative,
all odd-winding tail factors, and the displayed constants.
Negative controls reject wrong Majorana/ghost weights and
omitted commutators or winding terms. The program checks
those finite statements; the analytic proofs above establish
the stated uniform estimates. No Lean build is claimed.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149
[current]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md
[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/88f1891ae032b842649df4456ab73ad47d77da05/n1/research/wilson_one_loop_mass/README.md
[heat]: https://arxiv.org/pdf/hep-th/0306138
[oldthermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8f42f5bf4bb61d43eb6939bb2f60ebb6bcfc91fb/n1/research/cliff40_20261126/02/thermal_winding_bound.md

