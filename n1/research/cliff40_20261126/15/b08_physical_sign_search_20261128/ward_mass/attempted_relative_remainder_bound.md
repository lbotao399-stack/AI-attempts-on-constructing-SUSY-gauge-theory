# Exact remaining obstruction in the relative remainder estimate

28 November 2026. Human operator: Li Botao. Analyst: ChatGPT, GPT-6 Astra Pro,
`/root/ward_mass`. Original Wilson–Majorana B08.3; input
`db0a458c9ade46752a5707064ee9f1e0166d0bdb`. No completion credit.

## 1. The available moment bound is not small

The pinned complete physical response theorem, equation (9), gives the
actual kinetic-centered physical state
\(\rho=T^N/Z_m\) the bound

\[
\operatorname{Tr}\rho(1+4\,\mathrm{Casimir}_e)
\le3(10b)^2=300b^2,
\qquad
b=\beta+\frac1N\log\frac{Z_{\rm abs}}{Z_m}.
\]

The separately proved complete conjugated-difference inequality is

\[
\left|K^{-1/2}(U_eKU_e^{-1}-K)K^{-1/2}\right|
\le\frac2\beta\sqrt{1+4\,\mathrm{Casimir}_e}\otimes I_2.
\]

The relative difference commutes with the link Casimir. Tensor the
original state with the normalized identity on its two auxiliary color
positions. Squaring the complete inequality and using the actual
moment gives only

\[
\boxed{
\operatorname{Tr}\rho\,
\left|K^{-1/2}(U_eKU_e^{-1}-K)K^{-1/2}\right|^2
\le1200\left(\frac b\beta\right)^2 .}
\]

Here the displayed trace includes that normalized auxiliary identity.
At the positive endpoint the existing bounds imply
\(1\le b/\beta\le1+6/[N\beta(1+m)]\), so this available upper bound
tends to 1200 along the prescribed running coupling. It proves no
vanishing remainder. On the negative cap the existing bound for b also
contains \(12N^3\max(0,-m)/(1+m)\); that bound can grow with N.

## 2. Kinetic quarter powers retain a density price

The new valid kinetic estimate is

\[
\|K^{-1/4}[U_e,K]K^{-1/4}\|
\le12\|K\|^{1/2}/\sqrt\beta.
\]

The actual transfer is
\(T=(2\kappa)^{-6N^3}M_gKM_g\). Its density multiplication does not
commute with K. Consequently a quarter power of K cannot be identified
with a quarter power of T inside the actual thermal word.
The direct operator-concavity comparison retains the price

\[
M_gK^{1/2}M_g
\le\|M_g\|(M_gKM_g)^{1/2}.
\]

This follows by applying concavity of the square root to the contraction
\(M_g/\|M_g\|\). The full density norm can grow with spatial volume.
The known theorem does not cancel this price in the complete marked
current. The exact fractional-time inequality for c2 remains useful
only after a legitimate physical-time placement has been obtained.

## 3. The source-weighted form is still required

In the actual quadratic term the middle coefficient is the complete
\(vF_\kappa[\lambda^j(x)]\), with its open spinor index and all
coherent orders. Its gauge derivatives do not vanish. Thus a vacuum
Casimir moment cannot be substituted for the corresponding positive
form carrying this source and the original full current probe.

The exact color reduction in `complete_color_traced_remainder.md`
eliminates the symmetric two-Haar-derivative part. It retains four local
kinetic-score cross terms, the complete density/source derivative, and
the color-antisymmetric density derivatives. It does not prove their
bound relative to the original same-time current signal, strict
Wronskian, or original mass determinant.

Therefore the missing estimate is a bound or signed cancellation for
those entire source-weighted terms under the original thermal trace,
at a scale sufficient for the original numerator or strict residual.
The calculation above rejects the proposed use of the existing vacuum
moment and kinetic smoothing as that supplier. It does not show that
the required original physical estimate is false.
