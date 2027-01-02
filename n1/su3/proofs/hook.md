# Projection and period-independent local translation test

OpenAI Codex, 2027-01-01. Use [descent](descent.md) and
[momentum](momentum.md). We check the hypotheses involving
coefficients in [the shrinking band argument §§1–3](../../research/mass_gap_20261227/gap_sector_dec27.md).
All estimates are in the limit at the selected coupling.

Let $\Pi$ take the antisymmetric part with factor
$1/2$ in the first two slots and remove the three-form
and metric trace. Use the following tensor, continuing
lower time indices by $-i$ and taking the Hermitian
part after continuation,
\[
     D_{\lambda\mu\nu}=\Pi\left(\partial_\lambda\Theta_{\mu\nu}
                    -\tfrac38\partial_\nu C^3_{\lambda\mu}\right).
                                                                    \tag{1}
\]
Indeed $a_{i+}=h\bar J_{i++}$ in descent. Thus
$Q_\alpha C/h$ is $p_1\widetilde T_{2+,\alpha+}
-p_2\widetilde T_{1+,\alpha+}$. The vector piece
is $-3p_\alpha(p_1 R_{2+}-p_2 R_{1+})/4$.
The first $-1/2$ is from $C^1$ and the remaining
$-1/4$ from $C^3$ since $*dR=dR$ on the equal
dotted component by tensor §3. In the opposite
component both signs reverse. Thus (1) gives those
two differences exactly. The extreme current
components are mutually adjoint up to a nonzero
constant by the multiplicity-one blocks of low (1),
phase §2 and the reflected current, so both estimates
follow from the curl and its adjoint. Polarization
exhausts the two types $[3,1]+[1,3]$ of $\Pi$ by
subtracting two vector copies from two-form times
vector. The continued trace tensor is $-g$ for
$g=\operatorname{diag}(1,-1,-1,-1)$ and the continued
$C^3=i *_g dR$ with $\epsilon_{0123}=1$. The real
stress is unchanged by taking the Hermitian part.

For compact products $A$ the translation test
$L_R(a)=-\int\chi(\mathbf x/R) C^{\lambda\mu\nu}
D_{\lambda\mu\nu}$ of the shrinking band argument
(6)–(7) therefore works on the common smooth domain.
Here the test $C$ is made from $V=x^2 a\,\theta(t/R)/6$,
$B=dV$, $w_\mu=\partial^\lambda B_{\lambda\mu}$,
by taking $(3\partial_\nu B_{\lambda\mu}
-g_{\lambda\nu}w_\mu+g_{\mu\nu}w_\lambda)/2$.
It has zero trace and alternating part by $dB=0$,
and divergences $\partial_\nu w_\mu$ and $(dw)_{\lambda\mu}$
in first and third slot. It is a fixed smooth profile
of $x/R$, zero outside the time step. Thus the axial
term is an integral of $dw\wedge dR^{\rm ax}$ up
to a constant and spatial cutoff. Its boundary commutes
with $A$ for large $R$, since $\chi$ changes only
between radii 2 and 3 and the step changes within
$[-1,1]$. In the stress term replace $w$ by $a\theta$
by conservation, since these agree outside the step.
Momentum (1), plateau (3) on $A$ and its opposite
variation and the vanishing boundary commutator of
$C^3$ now give $[L_R(e_0),A]=[H,A]$, using
$T_{00}=-\Theta_{44}$. The three other tests give
the spatial generators with the signs of momentum
(3). This is an identity at all sufficiently large
radii, with lower bound determined by the support
alone. It uses neither the completion of the numerical
Ward contacts nor a gap.
