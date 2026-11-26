# Complete linear classical terms and their compact energy charge

**24 November 2026, America/Los_Angeles. Human operator: Li Botao.
AI author: ChatGPT GPT-6 Astra Pro, coordinating agent.**
Task stage45-energy-rough-20261124, Issue 91.
Input 8316bf4e302d1e3c734f433907e174c983628666.
Route: Wilson--Majorana. No milestone credit is claimed.

## 1. The actual term and its complete coefficient hypothesis

This companion to
[classical_energy_component.md](classical_energy_component.md)
keeps the fine-linear term in that note's exact identity (21).
The original compact component, its Gaussian, its physical dummy
normalization, its complete Majorana and original-source polynomial,
and all original cuts are unchanged.

Use the inherited \(W_i,Y_i,D_i,M_i,\mathcal M,\kappa_i\) notation
for a separate scalar family. Its actual term \(R_i^{(1)}(v)\)
is linear in the fine integration variables. Every canonical
coarse coefficient has its own nonnegative scalar envelope;
their sum, at the specified actual coarse radii and with the
full coefficient/support weights, must satisfy
\[
 |R_i^{(1)}(v)|_{\rm env}
       \le g^{3/2}M_i
                     \left(\sum_{e\in W_i}|v_e|^2\right)^{1/2}.
                                                               \tag{1}
\]
This hypothesis concerns the actual coefficient functions on the
guarded contours. A bound on a real total force is insufficient.
The footprint contains \(D_i=3|W_i|\) real coordinates, and its
full connected support \(Y_i\) also contains all coarse,
stationary and guard supports.

Require the explicit square-root moment
\[
 \mathcal M=
 \sup_x\sum_{i:x\in Y_i}
           e^{1024a|Y_i|}(D_i+1)\sqrt{M_i}<\infty.            \tag{2}
\]
All constants in (1)--(2) are uniform in the number of steps
and the volume in the application under consideration. Zero
envelopes give identically zero terms. If \(\mathcal M=0\),
this entire family is absent and no division by \(\mathcal M\)
is used below.

The physical scalar factor being treated is exactly
\[
                   \exp\left[-\sum_iR_i^{(1)}(v)/g^2\right].
                                                               \tag{3}
\]
No linear term is taken outside the fine integral. Each new
Mayer correction is extended by zero outside the original
principal balls of its full actual fine footprint, with the
same indicator for every coefficient. This is the inherited
auxiliary Gaussian extension and agrees with the unexpanded
physical integral.

## 2. One reserve per complete exponential

For \(\mathcal M>0\), choose
\[
 \kappa_0=
 \frac{\min\{1,\delta_0/(64p),h/(64\pi^2)\}}
                         {\max\{1,\mathcal M\}},
 \qquad
 \kappa_i=\frac{\kappa_0\sqrt{M_i}}{D_i+1}.                  \tag{4}
\]
The whole physical correction has its exact ordered expansion
\[
 e^{-R_i^{(1)}/g^2}-1
       =\sum_{k\ge1}\frac{(-1)^k}{k!}
                            (R_i^{(1)}/g^2)^k.              \tag{5}
\]
Set \(x=g^{-1}(\sum_{W_i}|v_e|^2)^{1/2}\) only in the
following elementary scalar inequality. For every \(k\ge1\),
\[
 \frac{x^k}{k!}
    \le \kappa_i^{-k/2}e^{\sqrt{\kappa_i}x}
    \le e^{1/4}\kappa_i^{-k/2}e^{\kappa_i x^2}.              \tag{6}
\]
The first bound is a single positive term of the exponential
series; the second follows from
\((\sqrt{\kappa_i}x-\tfrac12)^2\ge0\).

For every individual ordered coefficient/support list in (5),
combine (1) with (6). Its product envelope is multiplied by
\(\kappa_i^{-k/2}g^{k/2}e^{1/4}\), and the same single
quadratic factor
\[
       \exp\left[
              \frac{\kappa_i}{g^2}
                            \sum_{e\in W_i}|v_e|^2\right]    \tag{7}
\]
pays all internal powers. The reserve in (7) is assigned once
per selected physical exponential, not once per coefficient
or power.

The total list ratio for this exponential is at most
\[
 \frac{\sqrt g\,M_i}{\sqrt{\kappa_i}}
   =\frac{\sqrt g}{\sqrt{\kappa_0}}\,
                    M_i^{3/4}\sqrt{D_i+1}.                 \tag{8}
\]
Writing out the powers gives the rooted estimate directly:
\[
 \begin{split}
 &\sup_x\sum_{i:x\in Y_i}e^{1024a|Y_i|}
          \frac{\sqrt g\,M_i}{\sqrt{\kappa_i}}\\
 &\quad\le
 \frac{\sqrt{g\mathcal M}}{\sqrt{\kappa_0}}
       \sup_x\sum_{i:x\in Y_i}
          e^{1024a|Y_i|}(D_i+1)\sqrt{M_i}\\
 &\quad=
           \frac{\sqrt g\,\mathcal M^{3/2}}{\sqrt{\kappa_0}}.
 \end{split}                                                \tag{9}
\]
Indeed \((D_i+1)\sqrt{M_i}\le\mathcal M\) and
\[
 M_i^{3/4}\sqrt{D_i+1}
   =\frac{[(D_i+1)\sqrt{M_i}]^{3/2}}{D_i+1}
   \le\sqrt{\mathcal M}\,(D_i+1)\sqrt{M_i}.
\]

Thus the explicit condition
\[
                       g\le\frac{\kappa_0}{4\mathcal M^3}  \tag{10}
\]
makes every ratio in (8) at most one half. Marking a root
anywhere in each full support union and summing
\(\sum_{k\ge1}kt^{k-1}=(1-t)^{-2}\) yields the complete
primitive bound, before the weak trace charge,
\[
              4e^{1/4}
                   \frac{\sqrt g\,\mathcal M^{3/2}}
                        {\sqrt{\kappa_0}}.                 \tag{11}
\]
If coefficient supports vary, split the actual scalar sum
into fixed-support atoms or apply this same marked-root
identity to the original complete ordered support lists.
Nothing in (9)--(11) deletes a remote coarse or guard root.

## 3. Every rough subset and the whole selected family

For each actual rough set \(D\) and complement \(G\), (7)
splits exactly into
\[
 \exp\left[
       \frac{\kappa_i}{g^2}
                   \sum_{e\in W_i\cap D}|v_e|^2\right]\,
 \exp\left[
        \kappa_i\sum_{e\in W_i\cap G}|\phi_e|^2\right],
 \qquad v_G=g\phi_G.                                        \tag{12}
\]
The exterior Gaussian factor remains even when the same
atom already meets a compact bad core. Its matrix is
\(2\kappa_i I_{W_i\cap G}\le2\kappa_i I_{W_i}\).
No new strong cut or restoration action is introduced.

From (2) and (4), every selected family satisfies
\[
 p\sum_i2\kappa_i I_{W_i}\le\frac{\delta_0}{32}I,
 \qquad
 \sum_i\kappa_i I_{W_i}\le\frac{h}{64\pi^2}I.                \tag{13}
\]
Its trace charge is at most \(e^{1/8}\) per physical
factor, because
\[
 \frac{\operatorname{Tr}(2\kappa_i I_{W_i\cap G})}{\delta_0}
 \le \frac{2\kappa_0\sqrt{M_i}}{\delta_0}
 \le \frac{2\kappa_0\mathcal M}{\delta_0}
 \le\frac1{32p}<\frac18.                                    \tag{14}
\]
The finite primitive budget of the complete family is
therefore
\[
          4e^{3/8}
                \frac{\sqrt g\,\mathcal M^{3/2}}
                     {\sqrt{\kappa_0}}.                    \tag{15}
\]
For the target \(\epsilon_{\rm P}/4\), a sufficient
additional restriction is exactly
\[
       g\le
       \frac{\kappa_0\epsilon_{\rm P}^{\,2}}
                          {256e^{3/4}\mathcal M^3}.         \tag{16}
\]
All coefficients were bounded before the integral. The
whole-family matrix bounds precede any support-overlap
grouping or covariance forest.

## 4. Simultaneous centered and linear classical families

The centered family of the companion note and the present
linear family may both be retained. Allocate the primitive
budget as follows:

- the original nine families together: \(\epsilon_{\rm P}/2\);
- the additional centered family: \(\epsilon_{\rm P}/4\);
- the present linear family: \(\epsilon_{\rm P}/4\).

For the centered family, replace its displayed condition (4)
by the stronger last entry
\(\kappa_0\epsilon_{\rm P}/(16e^{1/8})\), using that family's
own \(\kappa_0,\mathcal M\). For the linear family use
(10) and (16). The two families have independent reserves;
their sums are bounded by adding the explicit estimates.

The inherited weak scalar matrices cost \(\delta_0/16\);
the two new families cost \(\delta_0/32\) each. Their sum
is \(\delta_0/8<\delta_0/2\), as required after the strong
rough cuts.

The inherited compact scalar growth is \(h/(16\pi^2)\);
the two additional reserves contribute \(h/(64\pi^2)\)
each. The total is \(3h/(32\pi^2)\), leaving
\[
 \frac{2h}{\pi^2}-\frac{3h}{32\pi^2}
        =\frac{61h}{32\pi^2}.                               \tag{17}
\]
The original compact Gaussian integral and bad-cell event
use \(h/\pi^2+h/(2\pi^2)=48h/(32\pi^2)\). Their unspent
coefficient is therefore \(13h/(32\pi^2)>0\). All \(244\)
dummy link factors per bad cell retain their original
physical denominator.

The exact mixed Majorana/source integration and the
original connected-component theorem then give the same
complete full-to-GOOD bound as in the companion note,
\[
 \|W_{\rm full}-W_{\rm GOOD}\|_{\sigma/2}
 \le\frac{4\sigma}{9}
           \exp\left[-\frac{hr^2}{4\pi^2g^2}\right].         \tag{18}
\]
For \(r=r_cg^{3/4}\), the exponent is
\(-hr_c^2/(4\pi^2\sqrt g)\). The allowed coupling interval
is the minimum of the inherited moving-radius interval,
\(1\), (10) and (16); it is strictly positive for each
finite positive \(\mathcal M\).

This is a simultaneous estimate of the original physical
integral. It neither changes its normalization nor
factorizes components joined by a common classical atom.
The usual forest differentiations act through the
independent Gaussian convolution, not through a hard
indicator or an assumed derivative of a real envelope.

## 5. What has and has not been proved for generated inputs

The value \(R_i(0)\), the fine-linear expression and the
complete centered remainder have three distinct exact
locations in the integral. The value remains in the
external physical scalar. The fine-linear term is
controlled here only if its complete actual coefficients
obey (1)--(2). The centered remainder is controlled by
the companion note's separate energy hypothesis.

A complete cubic classical remainder at a genuinely
controlled background of radius \(g^{3/4}\) can have a
force of order bounded by a constant times \(g^{3/2}\).
To use (1), its entire force expansion, actual stationary
composition, coarse coefficient envelopes and support
moment must be proved with that constant. One Taylor
coefficient or a pointwise force value does not establish
(1). A remainder that still contains an uncontrolled
quadratic contribution can have a larger force and is
not admitted by this statement.

The present proof supplies an all-degree, every-rough-set
component estimate for the complete admitted linear
family. It does not establish the needed force and
square-root moment for every generated interaction,
a next-input inclusion, or a physical critical mass
trajectory. The score remains 40.

