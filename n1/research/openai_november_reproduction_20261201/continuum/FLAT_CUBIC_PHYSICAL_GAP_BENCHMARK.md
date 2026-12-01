# Exact flat AP benchmark for a native cubic odd probe

The original interacting comparison \(M^{-1}X\le W_f XW_f\le MX\)
does not control an \(O(N^{-1})\) transfer-gap window. In its flat free
reference the cubic source has weight \(\Theta(N^{-6})\) in such a
window at a free mass of order \(N^{-1}\), but exponentially small
weight at the negative bare logarithmic pole scale. Neither estimate
changes the actual original gauge measure or proves its odd overlap.

## Transfer and cubic source

Use the free Wilson–Majorana operator (Wilson parameter one), periodic
spatial torus of side \(N\), and temporal AP ordinary trace at period
\(N\). Put \(V_s=N^3\) and \(p\in(2\pi/N)\mathbb Z_N^3\). The free
positive transfer relative to its occupied vacuum has one-particle
energies
\[
 B_p=1+m+\sum_{i=1}^3(1-\cos p_i),\qquad
 \cosh\epsilon_p-1=\frac{(B_p-1)^2+\sum_i\sin^2p_i}{2B_p}.
\]
Indeed the free Wilson inverse pole at \(p_0=i\epsilon\) satisfies
\((B_p-\cosh\epsilon)^2+\sum_i\sin^2p_i-\sinh^2\epsilon=0\).
At zero spatial momentum the one-body transfer has no pair mixing and
\(\epsilon_0=|\log(1+m)|\). The common vacuum factor cancels below.
The canonical quasifree diagonalization is color blind. For one color
and one fixed real canonical row \(\gamma_{x,c}\), write
\[
 \gamma_{x,c}=V_s^{-1/2}\sum_{p,j}\left[
 u_{pj}e^{ipx}b_{pjc}+\overline{u_{pj}}e^{-ipx}b^\dagger_{pjc}
 \right].
\]
Spin multiplicity is fixed and the coefficients are uniformly bounded
by unitarity of the BdG map. At \(p=0\) the selected spin basis can be
chosen with row \(b_{0,c}+b_{0,c}^\dagger\), up to phase and, for negative
mass, the uniform particle-hole swap.

Let \(f:\mathbb Z_N^3\to\mathbb R\) obey \(\sum_x f_x^2=1\) and set
\(W_f=i\sum_x f_x\gamma_{x,1}\gamma_{x,2}\gamma_{x,3}\) as in the original
cubic packet. The three distinct colors ensure that each surviving
transition flips exactly one occupancy in each color. There are no
cross-color self-contractions and no interference between different
labeled triples in an occupation basis. With unitary discrete
\(\widehat f\), a transition has squared matrix entry at most
\[
 V_s^{-2}
 \big|\widehat f(\sigma_1p_1+\sigma_2p_2+\sigma_3p_3)\big|^2 ,
\]
where \(\sigma_i=+1\) for creation and \(-1\) for annihilation, up to a
common reversal of all Fourier signs. Its oriented gap is
\(E=\sum_i\sigma_i\epsilon_{p_i}\). The unrestricted incoming AP
occupation probability supplies a factor bounded by
\(\exp[-N A]\), where \(A=\sum_{\sigma_i=-1}\epsilon_{p_i}\). Indeed
each required occupied mode costs \((1+e^{N\epsilon_{p_i}})^{-1}\le
e^{-N\epsilon_{p_i}}\). This is the ordinary AP trace, not a supertrace.

## Uniform upper and free sharpness

For a fixed \(L>0\), \(|E|\le L/N\) implies
\(\sum_i\epsilon_{p_i}\le 2A+L/N\). Write
\(e_{\min}=\inf_p\epsilon_p\). If \(3 e_{\min}>L/N\), a low-gap
transition must contain an annihilation. Splitting its incoming
Boltzmann factor into equal parts gives
\[
 1_{\{|E|\le L/N\}}e^{-N A}
 \le e^{L/4}\exp[-N e_{\min}/2]\prod_i e^{-N\epsilon_{p_i}/4}.
\]
The same inequality without \(e^{-N e_{\min}/2}\) is valid without
that exclusion. Uniformly at small \(|m|\) the dispersion obeys
\(\epsilon_p\ge c\,\operatorname{dist}(p,2\pi\mathbb Z^3)\) and
\(e_{\min}\ge c'|m|\): near zero momentum use the sine term; away
from zero the only possible simultaneous sine zeros have nonzero
Wilson sum. For the second claim, if \(|p|\ge\delta|m|\) the first
claim suffices; in the remaining ball the Wilson sum is \(O(m^2)\)
and \(|B_p-1|\ge |m|/2\). Thus \(\sum_p e^{-N\epsilon_p/4}\le C\).
Summing the spin labels and momenta with \(\|\widehat f\|_\infty\le1\)
gives a physical-window upper bound on the actual free trace:
\[
 \nu_{W_f}([-L/N,L/N])\le\frac{C_L}{N^6}
 \begin{cases}
 1,&\text{all small real }m,\\
 e^{-cN|m|},&3e_{\min}>L/N .
 \end{cases}
\]
The bound also holds in the free **global** color-singlet trace.
On each free incoming energy block the low-gap spectral functional
is a positive sum of squared amplitudes, so adding the singlet
projection only decreases its unnormalized numerator. The
unrestricted AP partition divided by the singlet AP partition
is at most the excitation partition
\(\prod_{p,j,c}(1+e^{-N\epsilon_p})\le e^C\), since a free
color-invariant vacuum belongs to the singlet sector. This global
projection is not the full Gauss projection with fluctuating links.

For the constant smear \(f_x=V_s^{-1/2}\), the zero-momentum
cubic creation term from that vacuum has norm \(V_s^{-1}\).
It is a color singlet by the invariant color volume form, and its
gap is \(3\epsilon_0\). The free vacuum incoming AP probability is
at least \(e^{-C}\) with or without the singlet restriction. This proves
sharpness of the \(N^{-6}\) exponent whenever \(3\epsilon_0\le L/N\),
e.g. at \(m=\mu/N\) with \(|\mu|<L/3\).

Thus this probe calls for \(N^3\) **amplitude** normalization in its
free physical-window test; its \(O(1)\) microscopic contact is not
its physical low-gap budget. At \(m=-b/\log N\) with fixed \(b>0\),
even every polynomial rescaling of this low-window weight vanishes
in the flat reference. The interacting signed critical overlap must
come from different low weight on the actual history. No claim is
made about the original interacting AP trace, X3, or a score.

## Both AP arcs at a macroscopic separation

The same mode calculation controls the full separated correlator rather
than only its gap projection. Inserting \(e^{-uE}\) gives before summing
the exact occupancy upper bound
\[
  e^{-NA-u(C-A)}=e^{-(N-u)A-uC},\qquad
  C=\sum_{\sigma_i=+1}\epsilon_{p_i}.
\]
Fix \(0<s<1/2\) and \(sN\le u\le(1-s)N\). Then the right side is at
most \(\exp[-(sN/2)\sum_i\epsilon_{p_i}]\exp[-3sN e_{\min}/2]\).
Summing the mode triples, and using the same singlet projection
comparison if desired, gives
\[
 0\le\frac{\operatorname{Tr}(X_{\rm flat}^{N-u}W_f
               X_{\rm flat}^{u}W_f)}{Z_{\rm flat}}
 \le C_s N^{-6} e^{-c_sN|m|}.
\]
Conversely the same zero-momentum vacuum-to-singlet term for constant
\(f\) gives a lower bound \(c_\mu N^{-6}\) throughout the physical
interior when \(m=\mu/N\) for fixed \(\mu\). These statements retain
both actual temporal AP arcs. They are still free reference statements.
