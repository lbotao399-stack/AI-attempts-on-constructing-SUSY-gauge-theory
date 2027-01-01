# The vacuum energy density vanishes for almost every coupling in an interval

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E14.2, F02 and D10.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **54142dc70262ef6c539af2ac14ae8c056a1e198c**. Use
[the trace note](overlap_trace_action_dec26.md),
blob **284a9a4bed0cebab61dec2d7a4937ac08386d964**,
[the sign note](overlap_vacuum_energy_sign_dec25.md),
blob **34a5280c8dd0e809cd45a65cf7f89ff23acee80f**,
[the algebra note](overlap_supercharge_algebra_dec25.md),
blob **5d6e73239bb2937d3225e85794f27910c7446791**,
[the action note](overlap_supercharge_action_dec25.md),
blob **407b0cef3ceed85256150d3a01715276e270ec4a**,
[the supercurrent note](overlap_supercurrent_separated_dec25.md),
blob **c7243f773b7215c5e43a3654569860108ad099b8**,
[the charges note](overlap_physical_charges_dec25.md),
blob **3748d6370edb846beba2f360eb611057151418b2**,
[the short-distance note](overlap_short_distance_dec25.md),
blob **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**,
[the products note](overlap_composite_products_dec25.md),
blob **cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6**,
[the hierarchy note](overlap_antiperiodic_hierarchy_dec25.md),
blob **d952bce1348f10fc89a440d6ccea41c82a26e0b8**,
[the volume note](overlap_antiperiodic_volume_dec25.md),
blob **d0b834d5678f515f8feec873a7cf4d8c76e14f85**,
[the note on translations](overlap_antiperiodic_states_dec25.md),
blob **29703740ecaae04097e2ee4d223ae7b8436f0ae7**,
[plane](overlap_gram_plane_dec25.md),
blob **c278ff8605df25b6f17d1f8dacf7f1de356e0ef6**,
[gram division](overlap_gram_division_dec25.md),
blob **2b7cb72a53c6974dfa4e8ec8715ca732257c0b6f**,
[first boxes](overlap_division_small_dec24.md),
blob **f96d956f87a57a263ab083e8f49b8460e0f8896c**,
[periods](overlap_division_periods_dec24.md),
blob **7cbd6f78332c2ed5471bdcd5f65be475bc184f77**,
[target](overlap_division_target_dec24.md),
blob **6936a3f4221a396b3ca9ba879d862c113940fb99**,
[trajectory](overlap_occupied_trajectory_dec24.md),
blob **861e6c03a5bd8857304e336f339076d1115f7b58**,
[running](overlap_occupied_running_dec24.md),
blob **52565373e8e22a80c3396679b6485691534042a8**,
[reset](overlap_occupied_reset_dec24.md),
blob **24c9d1a2838b102f244d857bf10b0a29ab61f043**,
[measure](measure_and_chiral.md),
blob **1fd51842e3580d4434ec28a75565c891257b1d13**, [components](overlap_occupied_components_dec24.md),
blob **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**,
[stationary](overlap_occupied_stationary_dec24.md),
blob **be6db9289afcec35ad04616a858153b785a437dd**,
[generated](overlap_occupied_generated_dec24.md),
blob **a13af93f6505d5b66921d18e16d2f1fcfe3a5bcb**,
[inherited](overlap_occupied_inherited_dec24.md),
blob **69098102f891afa35f8f070a4ebdbe44ab4218f6**,
[scalar](overlap_division_scalar_dec24.md),
blob **ada8435b94c8e452577f8dfbb943ba1707e3d01c**,
[bands](overlap_occupied_bands_dec24.md),
blob **f7332454fb005e30cec2a97a8cb97eaced2631b5**,
[lifts](overlap_occupied_lifts_dec24.md),
blob **fe1f110e8e3131c4253062172201c54d73afc2d4**,
[the center index](nonabelian_center_index.md),
blob **2d17682fdcb527df320e3797973cdd1b4a13802c**, and
[charged powers](overlap_charged_powers_dec25.md),
blob **0becea78f48aaa7516c8513f9be4e1d338b00cfa**.

The algebra note finds one number that the local fields do not fix: the vacuum number $m$, with
$\omega_\infty(\bar{\mathsf q}_{\dot\alpha}J_{\mu\alpha}(g))=m\,t^\mu_{\alpha\dot\alpha}\int g$. It is minus
the vacuum energy density in the additive normalization of the supersymmetry algebra, $e=-m/a$. The
sign note proves $e\ge0$. Here we prove $e=0$ for almost every value of the coupling at the reference scale in an interval, if the sequence of periods is chosen suitably (Theorem 1). The limits are along a fixed sequence of cutoffs.

This is Witten's argument with the index, for the torus with 't Hooft's magnetic flux, in the present construction.

The argument compares two ensembles on the same lattice with the same bare action. In the ensemble
**A** spin is antiperiodic on all axes. This is the ensemble of $\omega_\infty$. In the ensemble **P**
spin is periodic on all axes, and the gauge field is periodic up to two constant rotations that
anticommute in $SU(2)$. Then

* no color component has a zero mode at the flat connection, so P is under control in small boxes;
* the conserved spinor currents are periodic in P. So the flux of $\bar J$ around one $J$ is zero on the torus, and the vacuum
  energy density of P vanishes exactly;
* reflection positivity gives $0\le\mathcal Z_P/\mathcal Z_A\le1$ in the limit of zero spacing in each box.

So formally $\mathcal Z_P/\mathcal Z_A=e^{e\,\mathrm{Vol}}\le1$, and $e\le0$. The proof makes this
precise. The derivative of $\log(\mathcal Z_P/\mathcal Z_A)$ in the bare coupling is an insertion of the
action density. By the trace note it is $-4\varkappa e$ times the volume, with $\varkappa>0$ known. The same
lattice can be read as a box of side $3^i$ at one coupling, or of a smaller side at a smaller one. This gives a recursion
in the volume.

The result is conditional on the packets cited and on their November inputs. No grade is changed
here.

## 1. Two ensembles on one lattice

**A.** The box of side $d=3^i$, $i\ge0$, the depth $N$ and the displacement $\delta$ are as in §1
of the trace note. We take $\delta$ in the interval $I=[0,R_x/8]$ with $R_x=r_0/8$ of first boxes
§1. $\mathcal Z_A$ is the partition function at $\beta_{\rm bare}(\delta)$,
$D_{i,N}=e^{-u_0}\mathcal Z_A$, $V_s=(n_0dL^s)^4$, and $\mathcal V_i=3^{4i}$ is the physical
volume. $n_0$ and $x$ are the numbers of first boxes.

**P.** Let $\Omega_1,\Omega_2\in SU(2)$ be constant with $\Omega_1\Omega_2=-\Omega_2\Omega_1$, for
example $\Omega_1=\mathrm i\sigma_1$, $\Omega_2=\mathrm i\sigma_2$. In the ensemble P the links on
the covering lattice obey $U(b+n_Ne_\mu)=\Omega_\mu U(b)\Omega_\mu^{-1}$ for $\mu=1,2$, and are
periodic on the axes $3,4$. The two conditions are compatible, because conjugations by $\Omega_1$
and $\Omega_2$ commute. The letters obey $X(o+n_Ne_\mu)=\operatorname{Ad}(\Omega_\mu)X(o)$ on the
axes $1,2$ and are periodic on the axes $3,4$. In a suitable basis of the colors
$$
  \operatorname{Ad}(\Omega_1)=\operatorname{diag}(1,-1,-1),\qquad
  \operatorname{Ad}(\Omega_2)=\operatorname{diag}(-1,1,-1).                                       \tag{1}
$$
The plaquettes of the covering lattice are periodic up to conjugation. So the gauge weight and the
operator $D$ have the same local form as in A. $\mathcal Z_P$ is the partition function of P on
the lattice of A, with the **same** bare coupling $\beta_{\rm bare}(\delta)$. The integral over
the links of a period is with Haar measure. The Pfaffian is nonnegative by measure §§1–3, as in §3
of the hierarchy note, because at each configuration the seams are real matrices. So
$\mathcal Z_P\ge0$ for real couplings.

**Lifts.** Every operation of the packets is a local rule on the covering lattice. It commutes
with the translations by the coarse lattice and with gauge transformations, in particular with a
constant one. So it maps fields with the conditions of P to fields with the conditions of P, and
the integral over the links is over one period in each step. Two fields on a set of sites that
does not wind around the torus can be compared as follows. Such a set has a lift. On the lift the
conditions of P and of A are both removed by a site gauge transformation that is constant on each
sheet, with values in the group generated by the $\Omega_\mu$, and by the signs of spin. This
includes trees, predicates, tests, tags, gauge rows and the repair laws, since they are gauge
covariant functions of the links on the set. A row that winds around the torus carries in P the
product of the matrices (1) along its path. They are diagonal with entries $\pm1$ in one basis of
the colors, so they act on each color as signs of spin do. The kernels on the torus are
periodizations of kernels on the lattice, with these signs. The norms of the packets are sums of
absolute values over recorded paths, and signs do not change them. The estimates that use a gap or
an inverse, for the Gaussian and the stationary kernels, are made on the lattice and pass to the
torus by periodization, with the error stated in the proof of Lemma 1.

**Charge.** Put the matrices $\Omega_\mu$ into the links that cross the seams. Then P is the
ensemble of the center index note with a binary cochain that has the period $b_{12}=1$ and no
other. By its claim the index of the overlap operator is
$2(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})=0$ modulo four at every admitted field. The claim is
stated there for spin that is antiperiodic in time. The sign trace is constant on a path of flat
unitary twists of the shifts, which keep the plaquettes and the gap, as in §4 there. So it holds
for periodic spin too. The first equality of bands (6) compares two ranks on the same lattice by a
path of involutions with a gap. The gap depends on the plaquettes of the adjoint links only. So it
holds in P, and all ranks in P are those of $P_+$ modulo four. Hence the charge is zero modulo
four in P, as in §3 of the hierarchy note. *This uses that only one plane has a flux.* For
$b_{12}=b_{34}=1$ the index is two modulo four, and the statement is false. In particular the
brackets of an equation of motion have mean zero in P separately for each charge, and there is no
pair of two letters of the same type.

**One set of numbers.** For P we use the numbers of A at the same $i,N,\delta$: the couplings
$\beta_j$, the waves $z_j$, the scalars $u_j$, the comparison mass, and the matrices and
coefficients of all renormalized fields. So a field $O_N(v;g)$ of dimension three, $\frac72$ or
four is the same expression in the bare links and letters in both ensembles, if
$\operatorname{supp}g$ is short. For neutral even fields also $g=1$ is allowed, in both. We put
$$
    D^P_{i,N}=e^{-u_0}\mathcal Z_P,\qquad r_{i,N}=\mathcal Z_P/\mathcal Z_A,\qquad
    w_P(\,\cdot\,)=\mathcal Z_P\,\omega_P(\,\cdot\,)/\mathcal Z_A .                                                   \tag{2}
$$
$w_P$ is an unnormalized functional with $w_P(1)=r$. It makes sense also if $\mathcal Z_P=0$.

**Lemma 1.** *Let $C_L$ of first boxes §1, with $n_0\ge C_Lb(x)$, be fixed large enough after $L$.
Put $\nu_s=n_s/b(x_s)$. There is $c>0$ such that for $x$ large, uniformly in $i,N$ and $\delta$:*

* *(a) The arrays of P at the level $s$ on supports that do not wind, and those of A, differ on a
  common lift by at most $e^{-c\nu_s}$ times the bounds of these arrays, up to a fixed power of
  $x_s$ and $L^s$ for arrays with labels. This holds for the regular and exceptional rows, and for
  the arrays of fields and of products of fields with a given set of labels. It also holds for the
  scalar at one root that is extracted in the step to the level $s$, for each set of labels.*
* *(b) The arrays of P obey the bounds of reset (1) with $w(x_s)/500$ in place of $w(x_s)/1000$,
  without the statement on short zeros. First boxes (1) hold for P with the numbers of A and with
  a larger $C_{L,h}$. In particular $|D^P_{i,N}|\le e^{MV_0}$ on the complex disk, where it is
  holomorphic. The constant $M$ is that of first boxes (1), enlarged for P.*
* *(c) Theorems 1 and 2 of the products note hold for $w_P$ at each fixed period with
  $D(\delta)>0$, on a common subsequence of cutoffs.*

*Proof.* At the bare level the rows of the two ensembles agree on lifts. In one step the
difference of the outputs has two sources.

Let $\mathsf S_A,\mathsf S_P$ be the step in the two ensembles, and $E_A,E_P$ the inputs. Since the
short readings of $E_P$ are not zero, we write
$$
   \mathsf S_P(E_P)-\mathsf S_A(E_A)=\big[\mathsf S_P(E_A)-\mathsf S_A(E_A)\big]+\big[\mathsf S_P(E_P)-\mathsf S_P(E_A)\big] .
$$
In $\mathsf S_P(E_A)$ the entries of $E_A$ with supports that wind are taken with the signs of P.

*Winding.* In the first bracket only terms whose recorded paths wind around the torus contribute.
Such a term has a cover by balls of radius $b(x_s)$ with at least $c_1\nu_s$ elements. The input
$E_A$ has the short zeros. So by generated (1) and inherited (1), which hold at each prescribed
output exponent and include winding supports, the output is at most $Cw(x_s)$ also at an exponent
that is larger by a fixed number. The terms that wind cost therefore at most
$Cw(x_s)e^{-2c\nu_s}$. The one-particle kernels and the stationary rows on the torus are
periodizations of kernels on the lattice with exponential decay in units of the level, by the
common strip in bands and by stationary §5. They change by $e^{-2cn_s}$ up to powers of $x_s$. This
is smaller than $w(x_s)e^{-2c\nu_s}$, since $n_s\ge C_Lb(x_s)$ and $b(x_s)\ge(\log x_s)^2$. For
arrays with labels the same holds up to the power of $x_s$ and $L^s$ in (a).

*Differences of the inputs.* The second bracket is multilinear in the occurrences of the input. By
item 2 of components §1, which does not use the short zeros, the terms with an occurrence of the
input beside the principal one cost at most $pg$ times its norm. Each exceptional input is
attached to a region with a failed test, so by item 1 there and Cauchy's estimate its difference
costs $o(1)$ times its norm. The principal term is linear in $E_P-E_A$. By inherited (3), and with
the $L^4$ preimages of an anchor, it is at most $CL^4$ times the norm of this difference, if no
short zero is used. The power four occurs for a scalar. In A the short readings are removed by the
choice of the numbers of A. In P the same numbers are subtracted. What is left of these readings
is the reading of the difference, and it is not removed. We have $b(x_{t+1})\le2b(x_t)$,
$n_t=L^{t-s}n_s$ and $w(x_t)\le2w(x_s)$ for $t\ge s$. So the difference at the level $s$ is at
most $Cw(x_s)$ times
$$
        \sum_{t\ge s}(CL^4)^{t-s}\,e^{-2c\nu_t}\le e^{-c\nu_s} ,                                                              \tag{3}
$$
if $\nu_0\ge C_L$ is large enough compared with $\log(CL^4)$. This gives (a) and the first part of
(b), by downward induction, since $Ce^{-c\nu_s}\le10^{-3}$ for this $C_L$. First boxes (1) uses
the size of the rows, and not that the short readings are zero. The scalars that are left cost at
most $\sum_sV_se^{-c\nu_s}\le V_0$. The pairing with the bra does not use the seams. This is (b).
(c) follows from (a), (b), since the proofs in the products note use the total variation of the
density at a fixed level and a positive lower bound of $D_N$. $\square$

*Sums of scalars.* Let $Z^{(n)}$, $n=1,2,\dots$, be neutral even expressions in the bare fields
that are sums over all sites of translates of one local term. For example a field with the profile
one, or the pairs of §2 of the action note summed over the torus. Let $k^{(n)}_s$ bound, per root,
the arrays of $Z^{(n)}$ at the level $s$ in A, for a pair also the sum of the products of the
arrays of its two labels, and the scalar that is extracted in the step to the level $s$. The
scalars of A and P at the level $s$ differ by the winding at all levels $t\ge s$, so by at most
$\sum_{t\ge s}(CL^4)^{t-s}(x_tL^t)^Ce^{-2c\nu_t}k_t^{(n)}$. Multiply by $V_s$ and exchange the
sums. The total scalars in A and in P differ by at most
$$
      C\sum_{s\ge0}V_s\,(x_sL^s)^C\,e^{-c\nu_s}\,k_s^{(n)} .                                                              \tag{4}
$$
This tends to zero as $n\to\infty$ in a fixed box, if $k_s^{(n)}\le CL^{Cs}$ and $k_s^{(n)}\to0$
for each fixed $s$, because $\nu_s\ge c\,L^{\frac{19}{20}s}$.

## 2. The inequality

**Lemma 2.** *For real $\delta$, and for limits on a common subsequence of cutoffs,
$0\le D^P_i(\delta)\le D_i(\delta)$.*

*Proof.* We use the auxiliary integral $\widetilde N(1)$ of plane (1), with the comparison mass and
trajectory of A, and its analogue $\widetilde N_P$ with the seams of P. We show first
$$
                           |\widetilde N_P|\le\widetilde N .                                                              \tag{5}
$$
Start from A and change the conditions on one axis after the other: on the axis $\mu=1$ the spin
sign and the seam $\Omega_1$, on $\mu=2$ the spin sign and $\Omega_2$, and on $\mu=3,4$ the spin
sign. Consider one such change on the axis $\mu$, with the other axes in any state of this list.
The integral (1) of plane is microscopic. So we may rename the axes, with their seams, such that
$\mu$ is the time axis, as in §4 of the hierarchy note. The seams on the other axes connect sites
at equal time. They are real matrices on the letters, common to a row and its reflection, and
conjugations by constants on the links. So $A_-=\Theta_pA_+$ holds as in that section. Put the
seam of the axis $\mu$ at the second of the two planes. In plane (5) the channels at the exit have
the sign of spin and the color matrix, that is $C_1$ becomes
$$
   C_1^\Omega=\epsilon\sum_{\lambda}\mathrm i^q\,\Theta_p(\cdot)_{\lambda}\,\operatorname{Ad}(\Omega)_{\lambda\lambda'}(\cdot)_{\lambda'},\qquad\epsilon=\pm1 ,    \tag{6}
$$
with $\epsilon=1$ in A. The vector of a cut face at the exit is rotated by the action of $\Omega$ on
the fundamental tensor powers. So in the notation of plane (6) with $F=G=1$
$$
     \widetilde N^{\epsilon,\Omega}=\lim_{l\to\infty}\sum_{\alpha,\beta,\beta'}\epsilon^{|\beta|}\big\langle K_l[1]_{\alpha\beta},\;\mathsf T_{\beta\beta'}(\Omega)K_l[1]_{\alpha\beta'}\big\rangle ,   \tag{7}
$$
where $\mathsf T(\Omega)$ acts on the strings $\beta$ at the exit by the tensor powers of the
orthogonal matrix $\operatorname{Ad}(\Omega)$, and on the vectors of the cut faces by a unitary
matrix, and $|\beta|$ is the length of the string. The half-integral $K_l[1]$ is the same as for
$\epsilon=1$, $\Omega=1$. So by Cauchy–Schwarz
$|\widetilde N^{\epsilon,\Omega}|\le\lim\sum\|K_l[1]_{\alpha\beta}\|^2=\widetilde N^{1,1}$. Four
steps give (5).

*Removing the auxiliary integral.* Let $\widetilde u_0$ be the total scalar of $\widetilde N$ in
A. We show that at fixed $i$ and $\delta$
$$
      e^{-u_0}\mathcal Z_P-e^{-\widetilde u_0}\widetilde N_P\ \longrightarrow\ 0\qquad(N\to\infty) .                      \tag{7a}
$$
In A this is gram division (1) with $j=0$. So (5) gives $D_i^P\le D_i$, and $D_i^P\ge0$ since
$\mathcal Z_P\ge0$.

In P we give $\widetilde N_P$ the numbers of the comparison trajectory of A: couplings, waves and
mass coordinates. Let $\mathsf E_s$ and $\widetilde{\mathsf E}_s$ be the arrays at the level $s$,
regular and exceptional, of the original and of the comparison integral in A, and
$\mathsf E^P_s,\widetilde{\mathsf E}{}^P_s$ those in P. Differences and sizes of arrays, and of
numbers, are taken in the units (2) of gram trajectory. In this proof $C$ depends on $L,h$ and not
on $N,s$.

*(i) A and P.* The proof of Lemma 1 (a) applies to the comparison integral, with the allowance
$W_s$ of gram step (1) in place of $w(x_s)$. It satisfies $W_{t+1}\le2W_t$ by step §1, which is
all that (3) needs. The bounds of the step are (3) there and pair §§2, 3. They hold at each
prescribed cover exponent, if the full size of a winding support is counted. The short zeros hold
in A for the residual part at the levels $s<N$, and the scalar stencil has the factor $L$ per
step. In the first step from the level $N$, where the heat residual need not have the short zeros,
use the rough bound of step §2, which is at most $W_{N-1}/L$. So for all $s\le N$
$$
     \|\mathsf E^P_s-\mathsf E_s\|+\|\widetilde{\mathsf E}{}^P_s-\widetilde{\mathsf E}_s\|\le Ce^{-c\nu_s},                       \tag{7b}
$$
and the same for the scalar at one root that is extracted in the step to the level $s$. This
scalar includes the flat terms of reset (7) and the term at the entry of heat §3. In A and P they
differ by the error of a periodization.

*(ii) One level.* Let $s_0$ be the least level with $L^{s_0/2}\ge N$. Since
$\nu_s\ge c\,L^{\frac{19}{20}s}$, $\nu_{s_0}\ge cN^{\frac{19}{10}}$. In A the two integrals differ
at the level $s_0$ by at most $4\cdot2^{-(N-s_0)}$, by (4) of gram trajectory. With (7b)
$$
     \|\mathsf E^P_{s_0}-\widetilde{\mathsf E}{}^P_{s_0}\|\le4\cdot2^{-(N-s_0)}+Ce^{-c\nu_{s_0}}\le2^{-N/2}                        \tag{7c}
$$
for $N$ large. Here the winding is so small that no mixed estimate is needed.

*(iii) Below this level.* For $s<s_0$ both $\mathsf E^P_s$ and $\widetilde{\mathsf E}{}^P_s$ come
from the arrays at the level $s+1$ by the **same** step of P, with two sets of numbers. These sets
differ by at most $C2^{-(N-s)}$, by (4), (5) of gram trajectory. This includes the two parts of
the shift $\Delta_s$ of the coupling, by Cauchy's estimate for the step of A. The step is
holomorphic in the arrays and in the numbers, on lines that vary all of them with tests and
supports fixed, and it is bounded there without the short zeros, if a factor $CL^4$ is allowed.
This was used in the proof of Lemma 1. So by Cauchy's estimate the difference at the level $s$ is
at most $Cx_s^C$ times the sum of the difference at the level $s+1$ and of $2^{-(N-s)}$. There are
only $s_0\le C\log N$ steps, and $x_s\le C\log N$ in them. So for $s\le s_0$
$$
     \|\mathsf E^P_s-\widetilde{\mathsf E}{}^P_s\|\le(C\log N)^{C\log N}\,2^{-N/2}\le2^{-N/4}                                     \tag{7d}
$$
for $N$ large, and the same for the scalars at one root in the steps to these levels, in P and in A.

*(iv) Scalars.* Let $u^P_0$, $\widetilde u{}_0^P$ be the total scalars that are extracted in P
itself. The short constants of the arrays of P are extracted here too. The readings for the wave,
the coupling and the mass are left in the arrays, as in Lemma 1. Let $\Delta=u^P_0-u_0$,
$\widetilde\Delta=\widetilde u{}^P_0-\widetilde u_0$. By (7b) both are at most
$C\sum_sV_se^{-c\nu_s}\le CV_0$. In $\Delta-\widetilde\Delta$ the levels $s\ge s_0$ contribute at
most $C\sum_{s\ge s_0}V_se^{-c\nu_s}$. For $s<s_0$ write the term as the difference of the two
integrals in P minus that in A. By (7d) these levels contribute at most $C s_0V_{s_0}2^{-N/4}$,
and $V_{s_0}\le V_0(LN^2)^4$. So $\Delta-\widetilde\Delta\to0$.

*(v) The densities.* $d^P=e^{-u_0^P}\mathcal Z_P$ and
$\widetilde d{}^P=e^{-\widetilde u{}_0^P}\widetilde N_P$ are the integrals of the pairing of the
bra with the densities formed from $\mathsf E^P_0$ and $\widetilde{\mathsf E}{}^P_0$. The proof of
gram division (1) for $j=0$ uses only the sizes of the arrays and of their difference. With (7d)
it gives $|d^P|+|\widetilde d{}^P|\le e^{C(1+x)V_0}$ and
$|d^P-\widetilde d{}^P|\le2^{-N/4}e^{C(1+x)V_0}$. The left side of (7a) is
$e^{\Delta}d^P-e^{\widetilde\Delta}\,\widetilde d{}^P$, and it tends to zero. $\square$

## 3. The first boxes

Let $K$ be an integer that will be fixed in §5, depending on $L$ only, and $k'=kK$, where $L=3^k$.

**Lemma 3.** *There is $A_1$ with $D^P_{i,N}(\delta)\ge e^{-A_1V_0}$ for $0\le i<k'$, all $N\ge1$
and all $\delta\in I$.*

*Proof.* This is first boxes §§2–3. Now $n=n_0(i)\le C_{L,K}b(x)$. The configuration $U=1$ is
allowed in P. There the color $c$ has the seams (1) with periodic spin, so its momenta on the axis
$\mu\in\{1,2\}$ are in $\frac{2\pi}n(\mathbb Z+\frac12)$ if the entry of
$\operatorname{Ad}(\Omega_\mu)$ is $-1$. Each color has at least one such axis. So $|p|\ge\pi/n$
for all modes, and (2) there holds, by the same count of modes on dyadic shells. The free
projection has the rank of $P_+$. The rest of §§2–3 uses the chord ball about $U=1$, the
nonnegative marginal on its complement, and the first size bound, which holds for P by Lemma 1.
$\square$

## 4. The energy density and the derivative

Fix $i$ and a real $\delta$ in the interior of $I$ with $D_i(\delta)>0$. Let $a_i>0$ and $m_i$ be
the numbers of the algebra in this box for the functional $\omega=\omega_i$ of A, by §1 of the
trace note, and
$$
                                      e_i=-m_i/a_i ,                                                            \tag{8}
$$
which does not depend on the normalization of $J$.

**Lemma 4.** *Let $\mathfrak D=w_P-r_i\,\omega$ on neutral even fields $O(v;1)$ with the profile
one, for the limits at $\delta$. Then $\mathfrak D(O(v;1))=0$ for $v\in\mathcal N$ and for total
derivatives, and for the representatives $\Theta_{\mu\nu}$ of the trace note*
$$
                        \mathfrak D\big(\Theta_{\mu\nu}(1)\big)=r_i\,e_i\,\mathcal V_i\,\delta_{\mu\nu} .                             \tag{9}
$$

*Proof.* *Null fields.* By Lemma 1 of the algebra note $\mathcal N\cap\mathcal V_0$ is spanned by
the limits of the vectors of exact lattice relations $Y_N$, that is of its (10) and of (21) of the
action note. For each of them $Y_N(1)$ has the mean zero in A and in P, up to $e^{-c/a_N}$. This
includes the bracket $\tau_o$, which is the same function of the links near $o$. At each
configuration $\langle\Omega_+|X^\dagger=0$, so the mean of the relation is zero. By the rule for
the charge, which holds in P by §1, it is zero for each charge separately. By the proof there
$Y_N(1)=O_N(v_N;1)+\Delta_N+\nu_N$, as an identity of bare expressions. The number $\nu_N$ is
defined by the scalars in A, and $\Delta_N$ has arrays that are at most $C2^N(C/L)^{N-s}$ at the
level $s$. In P the integration of $\Delta_N$ leaves in addition the differences of the scalars,
which are $o(1)$ by (4). Since $w_P(1)=r$, the number $\nu_N$ cancels in $\mathfrak D$. So
$\mathfrak D(O(v;1))=0$ for the limit $v$. For a derivative of a bilinear the profile is
$\partial1=0$.

So $\mathfrak D$ is a linear function on the classes $\mathcal V_0/\mathcal N$.

*The flux of $\bar J$ around $J$.* Let $f^{(q)}\in C_c^\infty$ be one near zero, on the scale
$a_q$, let $\sum_{x\in a_q\mathbb Z^4}\chi_x=1$ be a partition of one on this scale, with
$f_x=f^{(q)}(\cdot-x)=1$ near $\operatorname{supp}\chi_x$, and
$$
     \mathcal J_q=\sum_x\bar J_{\nu\dot\alpha}(\partial_\nu f_x)\,J_{\mu\alpha}(\chi_x)                                       \tag{10}
$$
with the sum over the torus. In A each term has the value $m_it^\mu_{\alpha\dot\alpha}\int\chi_x$,
so $\omega(\mathcal J_q)=m_it^\mu_{\alpha\dot\alpha}\mathcal V_i$. In P the current $\bar J$ is
periodic up to nothing: it is a color singlet, and spin is periodic. So $1-f_x$ is a smooth
function on the torus, with a support that is separated from $\operatorname{supp}\chi_x$. The
current $\bar J$ of A, with its vector $u$, is a limit of bare currents that are conserved exactly
by the lattice identity (10) of the supercurrent note, separately for the charges $\pm1$, up to
terms that vanish. This is an identity in $U$ and the letters, local in $\operatorname{supp}f$. So
it holds in P as well, and $\bar J_\nu(\partial_\nu h)$ is zero in $w_P$ against all words
separated from $\operatorname{supp}h$. With $h=1-f_x$
$$
          w_P\big(\bar J_{\nu\dot\alpha}(\partial_\nu f_x)J_{\mu\alpha}(\chi_x)\big)=-w_P\big(\bar J_{\nu\dot\alpha}(\partial_\nu(1-f_x))J_{\mu\alpha}(\chi_x)\big)=0 ,\qquad w_P(\mathcal J_q)=0 .          \tag{11}
$$
In A this is not possible. There $\bar J$ changes its sign around the torus, and $1-f_x$ is not a
test function for it.

By §2 of the action note $\mathcal J_q=O(v_q;1)+\Delta_q+\nu_q$. Here $v_q$ is a vector of the
class $\bar{\mathsf q}_{\dot\alpha}J_{\mu\alpha}$, up to $o(1)$ in $\mathcal V_0/\mathcal N$, the
arrays of $\Delta_q$ and the scalars per root whose sum is $\nu_q$ are at most
$p_qP_qL^{-(q-s)/3}$ at the levels $s\le q$, where $P_q=L^{q/50}$ as in (12) of the action note,
and at most $CL^{Cs}$ at the levels $s>q$. The products of the two one-label arrays are at most
$p_qP_qL^{-\frac95(q-s)}$ for $s<q$, by (8) there. By (4) it is the same number in A and P up to
$o(1)$ for $q\to\infty$. Hence
$$
  \mathfrak D(O(v_q;1))=w_P(\mathcal J_q)-r_i\,\omega(\mathcal J_q)+o(1)=-r_i\,m_i\,t^\mu_{\alpha\dot\alpha}\,\mathcal V_i+o(1) .                               \tag{12}
$$
By (17) of the algebra note the class is $a_i\sum_\nu t^\nu_{\alpha\dot\alpha}\Theta_{\mu\nu}$
plus derivatives of $R$. The four matrices $t^\nu$ are independent. This gives (9). $\square$

**Proposition 1.** *Let $r_i=\lim r_{i,N}=D_i^P/D_i$ and $\varkappa_i=\frac{\pi^2}3\beta'_\infty$
with $\beta'_\infty$ as in the trace note for this $i,\delta$. Then*
$$
 \boxed{\ \partial_\delta r_i=-4\,\varkappa_i\,\mathcal V_i\,e_i\,r_i\ },\qquad
                         \tfrac{398}{399}\cdot\tfrac{\pi^2}3\le\varkappa_i\le\tfrac{400}{399}\cdot\tfrac{\pi^2}3 .                                       \tag{13}
$$

*Proof.* On the subsequence $D^P_{i,N}$ and $D_{i,N}$ converge uniformly with their derivatives
near $\delta$. In both ensembles
$\partial_\delta\log\mathcal Z=-\beta_N'\,\omega_\chi(\mathsf P_N(1))+6V_N\beta_N'$. So
$$
   \partial_\delta r_{i,N}=-\beta_N'\big[w_P(\mathsf P_N(1))-r_{i,N}\,\omega_N(\mathsf P_N(1))\big] .                                                     \tag{14}
$$
By (11) of the trace note, which is an identity between arrays on short supports,
$-\beta_N'\mathsf P_N(1)=x_NO_N(\theta;1)+y_N\mathsf Y_N(1)+\mathsf Q_N(1)+\nu_N$. This is an
identity of bare expressions, with one number $\nu_N$, and the bracket $w_P-r_{i,N}\omega_N$ is
zero on numbers. The scalars of $\mathsf Q_N$ are the same in A and P up to $o(1)$, by (4), with
$k_s\le C_\varepsilon L^{\varepsilon N-\frac13(N-s)}$. The value of $y_N\mathsf Y_N(1)$ is
exponentially small in both, and the arrays of $\mathsf Q_N$ at level zero are $O(L^{-N/4})$. By
Theorem 2 of the trace note and its proof $x_N\to-\varkappa_i$ on the subsequence. So
$\partial_\delta r_i=-\varkappa_i\mathfrak D(\theta;1)$, and (9) with
$\theta=\sum_\mu\Theta_{\mu\mu}$ gives (13). $\square$

For $\mathcal Z_A=e^{-e\mathrm{Vol}}$, $\mathcal Z_P=1$ this is what one expects: if $\delta$
increases by $\varkappa^{-1}\log\rho$ at a fixed number of sites, the physical side decreases by
the factor $\rho$.

## 5. The recursion in the volume

**One lattice, two boxes.** The lattice of $(i,N)$ is that of $(i-k',N+K)$, by periods §1. Let
$\delta\in I$. The bare coupling of $(i,N)$ at $\delta$ is that of $(i-k',N+K)$ at some $\delta'$.
Indeed $\beta_K$ of the second box is continuous and increasing in $\delta'$ by (4)–(6) of
trajectory, and by the next estimate it takes the value $x+\delta$. By periods §§1–2 the couplings
of the first at the level $s$ are those of the second at the level $s+K$. So by running (3), which
holds for the present spin by §2 of the hierarchy note, since the increments of the coupling, the
centers and the drift window are the same numbers,
$$
        \delta-\delta'=\beta_K-\beta_0\big|_{(i-k',N+K)}\in\big[\tfrac3{\pi^2}K\log L-B_L,\ \tfrac3{\pi^2}K\log L+B_L\big]\subset[1,C_1] ,           \tag{15}
$$
if $K$ is fixed large depending on $B_L$. This number depends on $L$ only, for $x$ large. For $x$
large $C_1<R_x/100$. The numbers $\mathcal Z_A$ and $\mathcal Z_P$ depend on the lattice and the
bare coupling only. So
$$
                                  r_{i,N}(\delta)=r_{i-k',N+K}(\delta') .                                                  \tag{16}
$$

**Labels.** Let $N_j\to\infty$ be a sequence such that for all $i$ and all integers $l\ge0$ the
functions $D_{i,N}$, $D^P_{i,N}$, $\beta_{q,N}$ converge along $N=N_j+lK$, locally uniformly near
$I$, and the functionals converge at the points where we need them. Denote the limits by an upper
index $[l]$. In particular $D_i^{[l]},D_i^{P[l]},r_i^{[l]},e_i^{[l]}$. The functionals are treated
as follows. At a given $\delta$ with $D_i^{[l]}(\delta)>0$ each further subsequence has a
convergent one for $\omega$, and (13) determines $e_i^{[l]}(\delta)$ from $D,D^P,\beta'$ whenever
$r_i^{[l]}(\delta)>0$. So there $e_i^{[l]}$ is one measurable function.

Put $u_i^{[l]}=-\mathcal V_i^{-1}\log r_i^{[l]}\in[0,\infty]$, and $e^-=\max(0,-e)$.

**Lemma 5.** *Assume the integrability estimate of Lemma 6 on the set where (13)
determines the energy, using zero elsewhere. Then all $u_i^{[l]}$ are
finite and absolutely continuous on $I$, with $\partial_\delta u_i=4\varkappa_ie_i$ almost
everywhere, and for $i\ge k'$, $\delta\in I$, $\delta\ge C_1$*
$$
     u_i^{[l]}(\delta)\le L^{-4K}\Big(u_{i-k'}^{[l+1]}(\delta)+C\int_I(e_{i-k'}^{[l+1]})^-\,\mathrm d\delta\Big) .               \tag{17}
$$

*Proof.* *The shift.* For $\delta\in I$, $\delta\ge C_1$ let $f_N(\delta)$ be the number $\delta'$
of (15). By (6) of trajectory $\beta_K(\delta')-\delta'$ in the box $(i-k',N+K)$ has a Lipschitz
constant of at most $\frac1{399}$. So $f_N$ is increasing with $|f_N'-1|\le\frac1{398}$. Since
$\beta_K$ converges uniformly along $N_j+lK$, so does $f_N$. The limit $f$ is continuous and
strictly increasing, and $\delta-f(\delta)\in[1,C_1]$.

*The limit of (16).* The quotient $r_i^{[l]}$ of two functions that are holomorphic near $I$ has
values in $[0,1]$ on $I$ off the zeros of $D_i$. So it extends to an analytic function on $I$,
which we denote in the same way. The functions $D_i^{[l]}$ and $D_{i-k'}^{[l+1]}$ do not vanish
identically, by target §1. So they have finitely many zeros on $I$. Let $\delta\ge C_1$ be a point
where $D_i^{[l]}(\delta)\ne0$ and $D_{i-k'}^{[l+1]}(f(\delta))\neq0$. This excludes finitely many
points, because $f$ is injective. By uniform convergence
$D_{i-k',N+K}(f_N(\delta))\to D_{i-k'}^{[l+1]}(f(\delta))>0$, and the same holds for $D^P$. So
(16) has the limit
$$
                    r_i^{[l]}(\delta)=r_{i-k'}^{[l+1]}\big(f(\delta)\big)\qquad(\delta\in I,\ \delta\ge C_1),                      \tag{16a}
$$
first at these points and then everywhere, because both sides are continuous. At the excluded points
nothing is said on the quotients at finite $N$. They need not converge there.

*Positivity.* First exclude identically zero ratios for all $l$ by induction on $i$.
For $i<k'$ use Lemmas 2 and 3. At a subsequent step the smaller continued ratio has
only finitely many zeros on $I$, so (16a) and strict increase of $f$ give a point
of positivity in $I'$. This part precedes any use of a logarithm or of integrability.
Now (13) determines $e_i$ off a finite set at each $i,l$. By Lemma 6 the derivative
$4\varkappa_i e_i$ of $u_i$ there is integrable. Integrating on either adjacent interval
rules out divergence to $+\infty$ at each exceptional point, including the endpoints.
Thus the continued $r_i$ is strictly positive throughout $I$. Divide the logarithm of (16a) by
$\mathcal V_i=L^{4K}\mathcal V_{i-k'}$. With $\delta'=f(\delta)$ this gives
$$
   u_i^{[l]}(\delta)=L^{-4K}u_{i-k'}^{[l+1]}(\delta')=L^{-4K}\Big(u^{[l+1]}_{i-k'}(\delta)-\int_{\delta'}^\delta4\varkappa_{i-k'}e_{i-k'}^{[l+1]}\Big) ,        \tag{18}
$$
and $-e\le e^-$. $\square$

## 6. Boxes with a large deficit

Let $H_i^{[l]}(\delta)=M-V_0^{-1}\log D_i^{[l]}(\delta)\ge0$ be the deficit of target §1, with
$V_0=(n_03^i)^4$.

**Lemma 6.** *(a) There are $\theta_0>0$ and $C$ with
$\int_Ie^{\theta_0H_i^{[l]}}\mathrm d\delta\le C$ for all $i,l$.*

*(b) For each $\eta>0$ there is $C_\eta$ with
$|e_i^{[l]}(\delta)|\le C_\eta\,e^{\eta H_i^{[l]}(\delta)}$ for all $i,l$ and $\delta\in I$ with
$D_i^{[l]}(\delta)>0$.*

*(c) For each $p<\infty$ the norms of $e_i^{[l]}$ in $L^p(I)$ are bounded, uniformly in $i,l$.*

*Proof.* (a) Use target §1 with $\delta=R_xt$. There $D_i=F\prod_aB_a$ with
$q\le(M+A)V_0/\log\frac32$ zeros, $V_0^{-1}(MV_0-\log|F|)\le3(M+A)$, and
$|B_a(t)|^{-1}\le2/|t-\operatorname{Re}a|$. With $\theta_0q/V_0\le\frac12$ the inequality of the
arithmetic and geometric mean gives
$$
      \prod_a|B_a|^{-\theta_0/V_0}\le1+\frac1q\sum_a\Big(\frac2{|t-\operatorname{Re}a|}\Big)^{1/2} ,
$$
and the integral of the right side is bounded.

(b) *Small cells.* Let $\ell=\frac12\,3^{-\bar m}$ with an integer $\bar m\ge0$, so that $d/\ell$
is an even integer for all $i$. Let $s=s(\ell)$ be a level with $a_sb_s\ll\ell$ such that $\ell$ is
a multiple of $a_s$. There is one, since $a_0=1/(32\cdot3^{j_0})$ and $L$ is a power of three. In
particular $L$ is odd. Put
the faces of the cells on link planes of the level $s$, that is
$x_\mu\in(k_\mu+\frac12)a_s+\ell\mathbb Z$. The reflections at these planes preserve the grids
$a_t\mathbb Z^4$ for $t\ge s$ and not the coarser ones. So we use the hierarchy at the levels
$t\ge s$ only.

Let $A$ be a product of at most $p$ currents and bilinears, normalized at level zero, with disjoint
supports in one cell of side $\ell$, at distances of at least $\delta_0\ell$ from each other and
from the faces, and profiles at most one in $C^5$. Then
$$
                 |\omega_i(A)|\le C_{\ell,p}\,\exp\{(H_i+M+1)\,(n_0\ell)^4\} .                                                        \tag{19}
$$
If $\ell$ is a multiple of $a_0$, this is the estimate (4)–(7) of the volume note and Theorems 3, 4
of the products note, with the constant $\kappa$ of (5) there at the level zero, where
$w_0\le|M-H_i|+\log2$ by target (2). For small $\ell$ make two changes.

*First, reflection.* The scalar of degree one of a bilinear is by §1 of scalar a sum over the
levels, $c_N(y)=\sum_{t<N}c_t(y)$, where $c_t$ is periodic under $a_t\mathbb Z^4$. Let $O_{(s)}$ be
the bilinear with $\sum_{t\ge s}c_t$ in place of $c_N$. It differs from $O$ by numbers at most
$C_\ell$, which do not depend on the functional. In the marks $\overline O$ of (1) of the note on
translations the mean $e_{d,N}$ cancels, and
$$
  O_{(s)}(f)-\overline O(f)=a_N^4\sum_yf(a_Ny)\Big[\sum_{t<s}\langle c_t\rangle-\sum_{t\ge s}\big(c_t(y)-\langle c_t\rangle\big)\Big],                                     \tag{19a}
$$
where $\langle\ \rangle$ is the mean over a period. This is a number that does not depend on the
functional either. Up to the term $\langle c_t\rangle(a_N^4\sum_yf(a_Ny)-\int f)$, whose sum over
$t$ tends to zero with $a_N$, the term $t\ge s$ is $-a_t^{-4}$ times the scalar at one root,
applied to the function $E_t(u)=a_t^4\sum_{z\in a_t\mathbb Z^4}f(z+u)-\int f$. Replace the sum by
the integral on one axis after the other. On one axis the error for a function $g$ with support in
a fixed interval is at most $Ca_t^m\sup|g^{(m)}|$, for each $m\ge1$. With $m=5$ for $f$ and $m=4$
for $\partial f$ this gives $\sup|E_t|\le Ca_t^5\|f\|_{C^5}$ and a Lipschitz constant of $E_t$ of
at most $Ca_t^4\|f\|_{C^5}$. In the test norm of the packets, with $\rho_t=L^{-9t/10}$, this is at
most $CL^{-\frac{49}{10}t}\|f\|_{C^5}$. The scalar at one root is at most
$C_\varepsilon L^{-(1-\varepsilon)t}$ in this norm, by the size of the arrays of a field of
dimension three. So the term $t$ is at most
$C_\varepsilon L^{(3+\varepsilon-\frac{49}{10})t}\|f\|_{C^5}$, and the sum is bounded uniformly in
$N$ and in the box. At a fixed period $\omega_i$ is invariant under all translations on separated
words in the marks $\overline O$, by Theorem 1 of the note on translations. Its proof is at fixed
period. There the exact invariance under $a_N\mathbb Z^4$, with the signs of the seams, holds for
all separated words on the torus. So reflection positivity holds for them at each pair of planes
at the distance $\frac d2$. The numbers (19a) are covariant under the reflections at link planes
of the level $s$: for $t\ge s$ because $c_t$ is, and for $t<s$ because $c_t$ is covariant at link
planes of the level zero, and its mean does not depend on the position of the plane. Hence it
holds at these planes for words in the marks $O_{(s)}$ and the currents, and so does the
chessboard estimate (6) of the volume note for the cells of side $\ell$.

*Second, pairing.* Pair the filled torus at the level $s$ instead of zero. Below $s$ no array is
needed. At the levels $t\ge s$ the reads of one root are in a bounded number of cells. So (4), (5)
there hold with constants that depend on $\ell$, and with the exponent $k_{s}(n_0L^s\ell)^4$,
$k_s=C_{p,\ell}(1+x_s)+w_0L^{-4s}$. The part with $w_0$ is $w_0(n_0\ell)^4$. This gives (19) for
$O_{(s)}$, and then for $O$.

*The number $m_i$.* Take $J$ with $|u|=1$ at level zero.
$m_i\,t^\mu_{\alpha\dot\alpha}\int g=\omega_i(\bar J_{\nu\dot\alpha}(\partial_\nu f)J_{\mu\alpha}(g))$
with $f,g$ supported in one cell. So $|m_i|\le C_\ell\,e^{(H_i+M+1)(n_0\ell)^4}$ by (19).

*The number $a_i$.* Let $q>s$, and let $A$ consist of labels normalized at the level $q$ on
profiles of this scale, in one cell of side $\ell$. In the proof of Theorem 2 of the
short-distance note use the cells of side $\ell$ and pair at the level $s$. There each array of
labels has the factor $p_qL^{-\frac{29}{10}(q-s)}$. The numbers $w_J$ are sums of scalars over all
levels. In the words $\mathcal W$ there take only the levels $t\ge s$, for the labels $O_{(s)}$, so
that they are covariant under the reflections above. The scalars at the levels $t<s$, for one
label or more, are at most $C_\ell\,p_qL^{-\frac{29}{10}q}$. So as for (19)
$$
   \Big|\omega_i(A)-\sum_\pi\epsilon_\pi\prod_{J\in\pi}w_J\Big|\le C_{\ell,p}\,p_q\,L^{-\frac{14}5q}\,\exp\{(H_i+M+1)(n_0\ell)^4\} .                                  \tag{20}
$$
With Theorem 1 of that note $\omega_i(A)$ is the free value up to
$\epsilon(q)+C_{\ell,p}L^{-2q}e^{(H_i+M+1)(n_0\ell)^4}$, with $\epsilon(q)\to0$ independent of
$i,l,\delta$. Let $\epsilon_1$ be a small number, depending on the free theory only, and let
$q=q(H_i)$ be the least level such that both terms are less than $\epsilon_1$. So
$L^{2q}\le C_\ell\,e^{(H_i+M+1)(n_0\ell)^4}$. In the proofs of Theorem 4 of the short-distance
note and of (9) of the charges note one compares finitely many fixed products at the scale $a_q$
with their free values, which are not zero. So with a small $\epsilon_1$ they give at this level
$q$
$$
      |\sigma_q|\ge\tfrac12,\qquad a_i\ge\tfrac12c_0\,s_q,\qquad s_q=|\Lambda_q\sigma_q|^2a_q^{-1}\widehat S_q^{\,-2}h^{-2} .                                                          \tag{21}
$$
The products of the matrices $L^{7/2}M_s^{(7/2)}$ and of their inverses are at most
$C_\varepsilon L^{\varepsilon q}$, by (3) of charged powers. So
$|\Lambda_q|^2a_q^{-1}\ge C_\varepsilon^{-1}L^{-\varepsilon q}$, and
$a_i\ge C^{-1}_{\varepsilon,\ell}\,e^{-\varepsilon(H_i+M+1)(n_0\ell)^4}$.

Choose $\ell$ with $2(n_0\ell)^4\le\eta$. This is (b). Then (c) follows from (a), with
$p\eta\le\theta_0$. $\square$

**Lemma 7.** *For each $H<\infty$*
$$
  \lim_{i\to\infty}\ \sup\big\{(e_i^{[l]}(\delta))^-:\ l\ge0,\ \delta\in I,\ H_i^{[l]}(\delta)\le H\big\}=0 .                                             \tag{22}
$$

*Proof.* Otherwise there are $\epsilon>0$, $i_n\to\infty$, $l_n$ and $\delta_n\in I$ with
$e_{i_n}^{[l_n]}(\delta_n)\le-\epsilon$ and deficits at most $H$. The packets and the volume note
give for the functionals $\omega_{(n)}$ of these boxes bounds that depend on $H$ only and not on
$n$. The couplings and waves at each fixed level are bounded. As in §4 of the volume note a
subsequence of the $\omega_{(n)}$ converges on all words to a functional $\omega'$ on four-space,
with convergent couplings, matrices and vectors $u$. It is of the type of $\omega_\infty$ with
$x_*=x+\lim\delta_n$. In the notes from the volume note to the sign note $\omega_\infty$ occurs
only through the uniform estimates, the relations at finite cutoff and period, and the convergence
of the data at finite levels. They do not use that $x_*$ is the same for all periods. So Theorem 2
of the sign note holds for $\omega'$, and $m'\le0$. By (19) and (21) the numbers $m_{i_n}$ are
bounded and $a_{i_n}$ is bounded and bounded below. They converge to $m'$ and $a'>0$, since each
is a quotient of values of the functional on fixed words, with a denominator that is not zero for
$\omega'$. So $e_{i_n}\to-m'/a'\ge0$, a contradiction. $\square$

## 7. The result

**Proposition 2.** *Let $I'=[C_1,R_x/8]$. Uniformly in $l$, as $i\to\infty$,*
$$
     \sup_{I'}u_i^{[l]}\to0,\qquad \int_{I'}|e_i^{[l]}|\,\mathrm d\delta\to0 .                                                  \tag{23}
$$

*Proof.* By (a) of Lemma 6 the measure of $\{H_i>H\}$ is at most $Ce^{-\theta_0H}$. With (c) and
Lemma 7
$$
         E_i:=\sup_l\int_I(e_i^{[l]})^-\,\mathrm d\delta\le|I|\,o_H(1)+C\,e^{-\theta_0H/2}\qquad\text{for each }H,
$$
so $E_i\to0$. Let $U_i=\sup_l\sup_{I'}u_i^{[l]}$. For $i<k'$ it is at most
$\mathcal V_i^{-1}(A_1+M)V_0<\infty$ by Lemma 3. By (17) $U_i\le L^{-4K}(U_{i-k'}+CE_{i-k'})$. So
$U_i$ is finite for all $i$, and $U_i\to0$. Finally
$$
  0\le4\int_{I'}\varkappa_ie_i\,\mathrm d\delta+4\int_{I'}\varkappa_ie_i^-\,\mathrm d\delta\,,\qquad
     \Big|\int_{I'}4\varkappa_ie_i\,\mathrm d\delta\Big|=\big|u_i(R_x/8)-u_i(C_1)\big|\le U_i ,                                              \tag{24}
$$
so $\int e_i^+\le C(U_i+E_i)\to0$. $\square$

**Theorem 1.** *Let $N_j$ be a sequence of cutoffs as in §5. For almost every $\delta\in I'$, with
a null set that depends on $(N_j)$, there is a sequence of periods $d=3^{i_n}\to\infty$ with
bounded deficits such that each four-space limit $\omega_\infty$ at $x_*=x+\delta$, with
$N\to\infty$ along $(N_j)$ and then $d\to\infty$ along a subsequence of these periods, has*
$$
 \boxed{\ e=0,\qquad\text{that is}\qquad \omega_\infty\big(\bar{\mathsf q}_{\dot\alpha}J_{\mu\alpha}(g)\big)=0\ \text{ for all }g\ } .                                              \tag{25}
$$

*Proof.* Take $l=0$. By (23) a sequence $i_n$ has $e_{i_n}(\delta)\to0$ for almost every
$\delta\in I'$. By Lemma 6 (a) and Fatou's lemma along $i_n$ the lower limit of the deficits is
finite for almost every $\delta$. Remove also the zeros of the $D_{i_n}$ and the exceptional set
of target §2. For each other $\delta$ pass to a subsequence, which depends on $\delta$, with
bounded deficits. This is the selection of target §2, and the volume note gives limits
$\omega_\infty$ along it. As in Lemma 7 $m_{i_n}\to m$ and $a_{i_n}\to a>0$. So
$e=\lim e_{i_n}=0$. $\square$

**Corollary 1.** *For $\omega_\infty$ as in Theorem 1:*

* *(a) In (18), (19) and (23) of the algebra note all numbers are zero. For $O\in\mathfrak M$ the
  fluxes $\mathsf q_\alpha O$ and $\bar{\mathsf q}_{\dot\alpha}O$ have the mean zero.*
* *(b) For the current two-point function of the sign note
  $0\le A_R(t)\le C_\varepsilon R^{-\frac25+\varepsilon}$ for $t\ge1$, $R\ge1$, $\varepsilon>0$.*

*Proof.* (a) By (23b) of the algebra note $\tilde m=m=0$, and the numbers in
$\bar{\mathsf q}\bar\Lambda$, $\mathsf q\Lambda$ are $-4m/r$ and $-4\tilde m/\bar r$. The other
fluxes have mean zero by charge, parity or inversion, by the paragraph on numbers there. (b) is
(15) of the sign note. $\square$

**Corollary 2 (corrected).** *The continued $\mathcal V_i^{-1}\log r_i=-u_i$ tends
uniformly to zero on $I'$. The pointwise cutoff limit of
$\mathcal V_i^{-1}\log(\mathcal Z_P/\mathcal Z_A)$ equals this function off the zeros
of $D_i$. The outer convergence of those limits is uniform on the complement of the
countable union of the zero sets. On all of $I'$ the original log pressures converge
strongly in every $L^p$, $1\le p<\infty$, first as $N=N_j\to\infty$ at fixed $i$
and then to zero as $i\to\infty$.*

See [common zeros §§1–4](vacuum_pressure_common_zeros.md) for the proof, a counterexample
to interchanging division and limits even with the volume recursion, and the precise
meaning of the derivative ratio. The selection in Theorem 1 already excludes the zeros.

## 8. What this gives and what it does not

* The energy density of the vacuum, normalized by the algebra of the currents, is zero. So the
  order parameters of the algebra note, which are the means of the top components of the chiral
  multiplets, vanish.
* $e=0$ is shown for almost every coupling in an interval, and along a sequence of periods that
  depends on the coupling, for limits in which the cutoffs $N$ run through a fixed sequence $(N_j)$
  first. We do not show it for the sequence of an arbitrary given $\omega_\infty$.
* It is **not** shown that the supercharges annihilate the vacuum. By Corollary 1 (b) the density
  of $\|\mathsf Q_R\Omega\|^2$ tends to zero, but not the norm itself. The means of fluxes of
  products of several separated fields are not discussed.
* Nothing is said on a mass gap, on the number of vacua, or on a gluino condensate.
* P is used as a tool at a fixed period only. No limit of P in four-space is constructed.
* The packets are written for signs on the seams, and not for constant color rotations. §1 argues
  that the local estimates carry over, because all operations are local and covariant under
  gauge transformations, the norms do not see the signs, and the kernels on the torus are
  periodizations. We did not go through the proofs of the
  packets again for P.
* The results of the trace note in a box are used at almost every coupling, with constants that
  depend on the box. The bounds of Lemmas 6 and 7, which are uniform in the box, do not use them.

**Relation to the gates.** The absolute normalization of the vacuum energy is one of the open
clauses of E14.2. The other one, the integrated action on the generators on a common domain, is
not addressed. **No grade is proposed here.**

## 9. Finite check

    python3 -I -B -W error check_overlap_vacuum_energy_zero_dec26.py

`PASS` from this folder. Needs Python 3.13 and NumPy 2. The checks are finite models, not proofs.

* (1), the lowest momenta of the three colors, and the compatibility of the two conjugations.
* The rule for the charge in §1 on a lattice with $4^4$ sites, for constant abelian fluxes: with
  one flux in the plane $12$ the index is zero modulo four, and with one more in the plane $34$ it
  is two. This holds for spin periodic on all axes, and for spin antiperiodic in time.
* The gauge part of (5) in two dimensions by characters, and the Cauchy–Schwarz step for (7) with
  random signs and unitary matrices.
* (9)–(13) in supersymmetric quantum mechanics with finite matrices. With the sign $(-1)^F$ in the
  trace the flux of one charge around the other is zero, without it the flux is the mean energy.
  The derivative of the logarithm of the quotient has the sign of (13).
* (16)–(18), (23) and (24) for quotients that depend on the physical side only.
* (7a)–(7d) in a recursion with one growing and one decreasing variable. The effect of winding on
  the growing variable does not tend to zero as $N\to\infty$, but its difference between two
  integrals does. The choice of $s_0$ and the sums in (iii) and (iv).
* (16a) for a shift with the bounds of (6) of trajectory, and quotients at finite cutoff that do not
  converge at a common zero of the limits.
* Lemma 6 (a) for zeros at random places and for zeros at one point.
* The sums (3), (4), the choice of $K$ in (15), and the exponents in (20) and (21).
* The cells of side $\frac12\,3^{-\bar m}$: the grids that the reflections at link planes of a
  level preserve, and the size of the terms in (19a) and of their derivative for a profile in one
  dimension.

No interacting functional is tested.

## 10. Review

A separate agent of the same model family as the author read the note three times with the task of
finding errors. It is an AI review and shares blind spots with the author.

*First reading.* It accepted the argument and found three gaps. The rule for the charge in P was
used without a proof. It is false for two fluxes, and is now taken from the center index note. The
decay in Lemma 1 was stated in the wrong variable, $n_s$ in place of $n_s/b(x_s)$. The comparison of
the two ensembles by lifts was not explained for color rotations. It also corrected the statement of
the theorem, which holds along a fixed sequence of cutoffs, an exponent in (20), and the credit to
Witten and 't Hooft.

*Second reading.* It accepted the repairs and asked for a new proof of the two bounds in Lemma 1,
since the source cited did not give the size used, and for a wider definition of $k_s$ in (4). While
making these changes the author found that the proof of Lemma 6 (b) was incomplete: the numbers
$w_J$ depend on the grids of the hierarchy, and reflections at arbitrary planes do not preserve
these. The paragraphs with (19a) are the repair.

*Third reading,* of the changed parts only. It confirmed the diagnosis and the identity (19a), and
found that the bound of (19a) used a norm that the packets do not control. It asked for this and
four smaller additions. They are made as it proposed, and were not read again.

It did not check the proofs of the packets, the November inputs, or the covariance of the trees and
repairs in the source.

*Reviews on [pull request
882](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/882)*,
of 26 December 2026, 02:14 UTC. They are labelled as an independent audit by another model family
and do not name the model. They hold the first submitted version for two gaps in proofs.

* In Lemma 2 the comparison of the original and the auxiliary integral in P needs a bound that is
  small in both the winding and the cutoff. The first version had only the product of two separate
  statements. The second half of the proof of Lemma 2, from (7a) on, is new. It compares the two
  integrals at a level of order $\log N$, where the winding is already smaller than $2^{-N}$, and
  uses a crude bound below it.
* In Lemma 5 the first version passed to the limit in quotients at moving points near common
  zeros. The reviewer gave a counterexample to this step and the outline of the repair. (16a) and
  its proof follow this outline.

They accept Lemmas 3, 4 and Proposition 1 given the transfer in §1, and Lemmas 6 and 7. For (19a)
they asked for the quadrature argument that is now in the text. The repairs were not read by that
reviewer when this version was submitted.

*The repairs.* A separate Claude agent then read the new part of the proof of Lemma 2, the new
proof of Lemma 5 with its use in Proposition 2, and the text at (19a), against gram division, gram
trajectory, gram step and gram pair. It found no gap in these parts. It asked for nine places to
be more precise, among them the first step from the level $N$ in (i) and the scalars in (iv), and
these are changed. It is again a reading inside one model family. It did not check the proofs of
the packets, §§3, 4 or Lemmas 6 and 7.

The checker catches all of $63$ deliberate changes. A reading of the new part of Lemma 2 by
another model family is asked for.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
