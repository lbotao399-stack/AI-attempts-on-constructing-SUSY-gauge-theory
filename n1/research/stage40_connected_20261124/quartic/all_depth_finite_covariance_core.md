# A fixed finite covariance core for every positive gauge reference

**24 November 2026. Human operator: Li Botao. Author: GPT-6 Astra Pro,
quartic agent. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This extends [finite_collar_gaussian_coefficients.md](finite_collar_gaussian_coefficients.md)
to the actual positive gauge references at every depth. The finite
covariance collar is fixed before the coupling and the physical length
cutoff are chosen. Every omitted covariance coefficient remains in an
exact connected series. The construction supplies the Gaussian part
of a uniform component theorem; it does not assert a running trajectory
or membership of an actual previous-scale output in an interaction class.

The scalar inputs are the actual finite positive atoms of
[positive_reference_localization.md](../compact/positive_reference_localization.md),
their [curved centering](../compact/all_depth_relative_centering.md), and the
complete moment in
[weak_energy_trace_and_fixed_angle.md](../compact/weak_energy_trace_and_fixed_angle.md).
The physical mean and unsplit action constants are those of
[all_depth_stationary_mean.md](../compact/all_depth_stationary_mean.md).

## 1. A bound for positive subfamilies, before cancellation

Retain the latter notes' constants \(c,A,N,\sigma_+,s_0,h_0\), with
\[
                              h_0=c/13632.
\tag{1}
\]
Choose an original-word support exponent
\(0<a\le\min\{\sigma_+/32,1\}\). If later input norms require a
smaller exponent, make this choice smaller at this stage. Let
\(\mathcal M\) be the explicit sum of (15) and (16) of the weak-energy
note, at this \(a,s_0\). Fill every visited coarse cell by all its
eighty-one fine sites, including all actual staircase arguments. Set
\[
 b_H=2a/81,\qquad
 \mathcal M_{\rm filled}=81\mathcal M,\qquad
 M_H=\max\{1,H_0,2\mathcal M_{\rm filled}^2/s_0^2\}.
\tag{2}
\]
Here \(H_0\) is the complete unsplit Hessian bound in the stationary
mean note. The extra positive-list bound in (2) is necessary: taking
a positive subfamily can remove cancellations in the unsplit word list.

Indeed the original moment implies, for each positive atom,
\(\sqrt{M_i}\le\mathcal M_{\rm filled}\). Therefore
\[
 \sup_x\sum_{i:x\in Y_i}e^{b_H|Y_i|}M_i
 \le\mathcal M_{\rm filled}^2.
\tag{3}
\]
Extraction of the entire fine quadratic degree costs at most
\(2/s_0^2\) in the sum of all scalar matrix entries. Consequently
every positive Hessian subfamily has complete row, column, and rooted
coefficient budgets at most \(M_H\), at coarse radius \(s_0\) and
support exponent \(b_H\). These are individual coefficient envelopes
before any supremum or sum is interchanged.

Let \(H_E\) be either the full centered reference Hessian or the actual
finite-length centered reference Hessian. The curvature restriction in
the centering theorem gives
\[
                         h_0 I\le H_E(0)\le M_H I.
\tag{4}
\]
The onsite positive bracket of its exact decomposition is always kept.
Its compensation constants are absolute word majorants fixed by the
declared curvature bound, depth and length parameters. Their dependence
does not introduce an additional coarse-field functional argument.

For finite length \(L\), the onsite bracket may depend on \(L\).
We select positive atoms from that actual decomposition; we do not
identify its short selection with the differently centered physical
reference at a smaller length. This distinction preserves positivity
without asserting a false monotonicity of curved physical Hessians.

## 2. A complete and explicit long-Hessian tail

Keep every local and finite-core positive atom. For pair atoms write
\(\ell(y,z)=2(|y|_1+|z|_1)+8\), as in the scalar localization.
For any integer cutoff \(l\ge4N+8\), remove from the Hessian core
only pair atoms with \(\ell>l\). Their centered positive-word bound is
\[
 M_{y,z}\le1664A^2\ell^3
                e^{12s_0\ell-\sigma_+(|y|_1+|z|_1)}.
\tag{5}
\]
All matrix endpoints and actual coarse supports remain in the atoms.
Define the positive constants
\[
\begin{split}
 m_H&=\sigma_+-24s_0-4a\ge5\sigma_+/8,\\
 B_H^{\rm tail}
 &=\frac{81\cdot19968A^2}{s_0^2}
   e^{96s_0+16a+m_H/4}\,8^4\,4!
       \left(\frac4{m_H}\right)^4
       \left(\frac{1+e^{-m_H/4}}{1-e^{-m_H/4}}\right)^8,\\
 \varepsilon_H(l)&=B_H^{\rm tail}e^{-m_H(l-8)/4}.
\end{split}
\tag{6}
\]
The complete row and rooted budgets of the removed Hessian obey
\[
               \|H_E-H_{\rm core}\|_{\rm row},\quad
               \|H_E-H_{\rm core}\|_{\rm root}
                         \le\varepsilon_H(l).
\tag{7}
\]
To verify the constants, multiply (5) by six orientations, at most
\(\ell\) original translated roots, the root-filling factor eighty-one,
and the quadratic extraction factor \(2/s_0^2\). The resulting factor
is \(81\cdot19968A^2/s_0^2\) times \(\ell^4\). The support weight
contributes \(e^{2a\ell}\). Reserving half the remaining decay gives
\(e^{-m_H(l-8)/4}\). Finally,
\[
 \ell^4\le8^4(w+1)^4
 \le8^4\,4!(4/m_H)^4e^{m_H(w+1)/4},
 \qquad w=|y|_1+|z|_1,
\]
and the eight one-dimensional geometric sums give (6).

All removed Hessian atoms are positive semidefinite at the real center,
because their full scalar atoms are nonnegative and have zero value and
gradient there. Hence, exactly,
\[
 H_E=H_{\rm core}+R_H,\qquad
                 0\le R_H\le\varepsilon_H(l)I,\qquad
                 H_{\rm core}\ge h_0 I.
\tag{8}
\]
The same bounds hold when only the atoms up to the physical cutoff
\(L\) were present initially. We require \(L\ge l\); enlarging the
previous explicit choice of \(L(g)\) by this fixed lower bound preserves
its entire retained-tail estimate.

## 3. Numerical inverse constants independent of the core length

These constants will be used only for numerical domination. Put
\[
\begin{split}
 \kappa&=\min\{b_H/2,h_0b_H/(4M_H),1\},\\
 S_t&=\left(\frac{1+e^{-t}}{1-e^{-t}}\right)^4,\\
 A_1&=\frac{96}{h_0\kappa}S_{\kappa/4},\\
 \tau&=\min\{\kappa/2,1/(16M_HA_1)\},\qquad
 R_\Sigma=192M_HS_\tau .
\end{split}
\tag{9}
\]
They depend on the actual reference parameters, not on \(l,L,g,j\).
For an exponential spatial conjugation, a connected Hessian atom
changes by at most its weighted entry budget times
\(2\kappa/b_H\). Thus the change in the whole core is at most
\(h_0/2\). This uses its actual complete entry envelope from (3).

Once the finite covariance below has been chosen, this gives
\[
                |(C_N)_{uv}|\le(2/h_0)e^{-\kappa\operatorname{dist}(u,v)}.
\tag{10}
\]
For every active subset and every positive forest multiplier, its
onsite-subtracted covariance will have lower bound \(1/(8M_H)\).
Its first weighted commutator moment is at most \(A_1\), since
there are at most twelve scalar gauge coordinates per fine site.
A second exponential conjugation then gives
\[
 |(\Sigma_{N,T}^{-1})_{uv}|
       \le16M_He^{-\tau\operatorname{dist}(u,v)},\qquad
 \|\Sigma_{N,T}^{-1}\|_{\rm entry\ row}\le R_\Sigma.
\tag{11}
\]
No functional support is assigned to an inverse from (10) or (11).

## 4. A finite polynomial with a positive covariance comparison

Set \(\lambda=2M_H\). For a core length \(l\), let
\[
 R=2l+64,\qquad S=I-H_{\rm core}/\lambda,
 \qquad q=1-h_0/(2\lambda).
\tag{12}
\]
The radius \(R\) contains the original finite paths, the whole declared
fixed core box, the normalized-kernel supports, and the coarse-cell fill.
In particular the core box has Manhattan diameter at most \(8N+32\),
whereas \(2l+64\ge8N+80\). The
complete coarse coefficient radius
\[
             \rho_H=s_0\min\{1/2,h_0/(4M_H)\}
\tag{13}
\]
gives \(\|H_{\rm core}(z)-H_{\rm core}(0)\|\le h_0/4\).
Thus \(\|S(z)^k\|\le q^k\) on this entire complex polydisc.
On the real domain \(S\) is positive semidefinite.

Choose an integer \(N_0\ge1\) with
\[
                  12(2RN_0+1)^4q^{N_0}\le1/32.
\tag{14}
\]
One explicit choice is the ceiling of
\[
 \max\left\{1,\frac2{1-q}
 \log\max\left[e,9216(2R+1)^4
                         \left(\frac2{1-q}\right)^4\right]\right\}.
\]
The fourth term of the exponential series proves this sufficient bound.
Define
\[
\begin{split}
 V_0&=[4R(N_0+1)+3]^4,\qquad
 s=\rho_H/(48V_0),\\
 b_{\rm core}&=\min\{b_H/4,\log(4/3)/V_0\},\qquad r_0=1/12,\\
 B&=\frac{32}{\lambda}(2R+1)^4
                   \frac{1+11q+11q^2+q^3}{(1-q)^5},\\
 R_{\rm core}&=B/(1-r_0),\qquad
 R_{\rm core}^{\rm root}=12V_0B/(1-r_0)^2.
\end{split}
\tag{15}
\]
For each separate endpoint entry of the whole matrix power first use
the bound \(q^k\), then Cauchy's formula on its actual finite support.
The scalar endpoint count is at most \(12(2Rk+1)^4\). Coarse Cauchy
summation costs less than two; its support weight costs at most \(4/3\).
Therefore
\[
 T_0=\lambda^{-1}\sum_{k<N_0}S^k,
 \quad R_0=S^{N_0},\qquad
 \|T_0\|_{\rm row}\le B,\quad
 \|R_0\|_{\rm row}\le r_0.
\tag{16}
\]
The rooted versions cost at most \(12V_0\). The exact connected series
\(C_{\rm core}=T_0\sum_{k\ge0}R_0^k\) has the budgets in (15).

For \(N=nN_0\), set
\[
 P_N=\lambda^{-1}\sum_{k<N}S^k,
 \quad\alpha_l=(1+\varepsilon_H(l)/h_0)^{-1},
 \quad\boxed{C_N=\alpha_lP_N.}
\tag{17}
\]
The number \(\alpha_l\) is the fixed upper-bound constant in (6),
not a function of the external coarse field. If
\(\varepsilon_H(l)\le h_0\), then \(\alpha_l\ge1/2\).
From (8),
\[
 H_E\le(1+\varepsilon_H(l)/h_0)H_{\rm core},\qquad
 \alpha_l C_{\rm core}\le C_E:=H_E^{-1}.
\]
Since \(0\le S^N\le I/2\) by (14), this proves the exact Loewner bounds
\[
 \frac{\alpha_l}{2}C_E\le C_N\le C_E,
       \qquad \frac1{4M_H}I\le C_N\le h_0^{-1}I.
\tag{18}
\]
Take the independent onsite Gaussian covariance to be
\(c_0I\), with \(c_0=1/(8M_H)\). The claimed lower bound on
\(\Sigma_{N,T}\) in section 3 follows for every positive forest
multiplier, including every active principal submatrix.

The whole active covariance and its whole inverse depend only on the
actual finite collars
\[
                     L_N=R(N+1)+64,\qquad K_N=(2L_N+1)^4.
\tag{19}
\]
Attach their union once to the original active anchors of a Gaussian
forest component. This is a declared functional support, not a new
exclusion. Its size is at most \(K_N\) times the original support size.

## 5. The complete constant covariance tail

Suppose \(R_{\rm core}\varepsilon_H(l)=\theta_H<1\). The identity
\[
 C_E=C_{\rm core}\sum_{k\ge0}(-R_HC_{\rm core})^k
\tag{20}
\]
retains every positive tail atom with its original support. It gives
\[
\begin{split}
 \|C_E\|_{\rm row}
       &\le\frac{R_{\rm core}}{1-\theta_H}=:R_E,\\
 \|C_E\|_{\rm root}
       &\le\frac{R_{\rm core}^{\rm root}
                       +R_{\rm core}^2\varepsilon_H(l)}
                        {(1-\theta_H)^2}=:R_E^{\rm root}.
\end{split}
\tag{21}
\]
The exact perturbation of (17) is
\[
 \boxed{\Delta C=C_E-C_N
   =(C_E-C_{\rm core})+(1-\alpha_l)C_{\rm core}
                         +\alpha_l(C_{\rm core}-P_N).}
\tag{22}
\]
All three constant terms remain. At the common coefficient radius and
support exponent from (15),
\[
 \|\Delta C\|_{\rm row}\le
 \frac{R_{\rm core}^2\varepsilon_H(l)}{1-\theta_H}
 +(1-\alpha_l)R_{\rm core}
 +\frac{B r_0^n}{1-r_0}=:d_C.
\tag{23}
\]
Its root bound is finite and explicit: the three respective terms are
\[
\begin{split}
 &\frac{R_{\rm core}^{\rm root}\theta_H(2-\theta_H)
                   +R_{\rm core}^2\varepsilon_H(l)}{(1-\theta_H)^2},\\
 &(1-\alpha_l)R_{\rm core}^{\rm root},\\
 &12V_0B r_0^n
       \left[\frac{n+1}{1-r_0}
                         +\frac{r_0}{(1-r_0)^2}\right].
\end{split}
\tag{24}
\]
This construction is uniform in the finite reference cutoff \(L\).
The analytic families used to prove these complete functional bounds
do not change the exact Gaussian in the integration chart: that
Gaussian is frozen at its actual real coarse base. Every positive
coarse-degree action variation remains among the physical coefficient
activities. No covariance variation is counted twice.

## 6. Strong cuts, weak trace charges, and the density target

Let the actual simultaneous strong envelope matrices obey
\[
           V=\bigoplus_iV_i\ge0,
                  \qquad H_E-V\ge h_{\rm cut}I>0.
\tag{25}
\]
This is the positive-cut input to be checked in the physical matching;
it is not created by shrinking a coarse Taylor radius. Choose
\[
 q_{\rm Holder}=2\left\lceil\max\{2,M_H/h_{\rm cut}\}\right\rceil,
 \qquad p=\frac{q_{\rm Holder}}{q_{\rm Holder}-1},
 \qquad\delta_0=\frac{h_0}{q_{\rm Holder}-1}.
\tag{26}
\]
The Loewner bound (18) gives
\(V^{1/2}C_NV^{1/2}\le(1-h_{\rm cut}/M_H)I\).
It survives every positive block forest multiplier. Consequently
\[
 C_{N,T}^{-1}-pV\ge\delta_0 I,
 \qquad
 \mathbb E_{C_{N,T}}e^{p\phi^TV\phi/2}
                \le(q_{\rm Holder}-1)^{\operatorname{rank}V/2}.
\tag{27}
\]
The rank is that of the actual strong cut, not of any subsequently
extended source or background support.

Selected weak matrices obeying \(p\sum_iW_i\le\delta_0I/2\)
cost instead the individual trace factors
\(\exp[\operatorname{Tr}W_i/\delta_0]\), by the independently
reviewed weak-energy lemma. The remaining precision is at least
\(\delta_0/2\). This is the reserve used in the rest of this note.

For the normalized active Gaussian density put
\[
 \theta=R_\Sigma d_C,\qquad
 \eta=\frac{R_\Sigma^2d_C}{1-\theta},\qquad
                             t=8p\eta/\delta_0.
\tag{28}
\]
The exact determinant and inverse trace series have coefficient envelope
\((1-\theta)^{-D/2}e^{\eta|\psi|^2/2}\).
The independent onsite decomposition has
\(\|c_0C_{N,T}^{-1}\|\le1/2\), so the joint precision after weak
tilting is at least \(\delta_0/8\). Thus (28) is the correct further
density parameter. A disjoint physical hard-test block of dimension
\(d_b\) retains
\[
        2^{d_b/(2p)}
             \exp[-(1-t)\delta_0R^2/(8p)].
\tag{29}
\]
For the fixed physical angle of the weak-energy theorem, \(R=r/g\).

Fix \(0<\omega\le\min\{1,a_{\rm in}/4\}\), where
\(2a_{\rm in}>0\) is the already chosen fine support reserve of the
actual input activities. The sufficient target is
\[
\begin{split}
 \theta_{\rm max}&=\min\left\{\frac14,\frac\omega{24},
                  \frac{\omega\delta_0}{384pR_\Sigma}\right\},\\
 d_{\rm target}&=\theta_{\rm max}/R_\Sigma.
\end{split}
\tag{30}
\]
It gives \(t\le\omega/24\). The two normalized-density determinant
charges cost at most \(e^{\omega|Y_i|}\) on each original activity,
since its actual Gaussian dimension is at most \(12|Y_i|\).

## 7. Explicit fixed choices that attain the target

Here the core length can be chosen without a circular dependence on
the physical cutoff or coupling. The constants in (9), (26), and (30)
are independent of that length. Put
\[
\begin{split}
 K_C&=\frac{12}{11}\frac{32}{\lambda}
       131^4\frac{1+11q+11q^2+q^3}{(1-q)^5},\\
 K_1&=e^{2m_H}B_H^{\rm tail}
  \max\left\{\frac1{h_0},2K_C,
          \frac{2(2K_C^2+K_C/h_0)}{d_{\rm target}}\right\}.
\end{split}
\tag{31}
\]
The constant 131 uses \(R=2l+64\), so
\(2R+1\le131(1+l)\). Therefore
\(R_{\rm core}\le K_C(1+l)^4\).
Choose
\[
 l=\left\lceil\max\left\{4N+8,1,
 \frac8{m_H}\log\max\left[1,
           256\,8!\left(\frac8{m_H}\right)^8 K_1\right]\right\}\right\rceil.
\tag{32}
\]
The inequality
\((1+l)^8\le256\,8!(8/m_H)^8e^{m_Hl/8}\) for \(l\ge1\)
shows, term by term, that
\[
 \varepsilon_H(l)\le h_0,\qquad
 R_{\rm core}\varepsilon_H(l)\le1/2,\qquad
 (2R_{\rm core}^2+R_{\rm core}/h_0)\varepsilon_H(l)
                                      \le d_{\rm target}/2.
\tag{33}
\]
After this fixed choice construct (14)--(16), and choose
\[
 n=\max\left\{1,
 \left\lceil\frac{\log[2B/((1-r_0)d_{\rm target})]}
                         {\log12}\right\rceil\right\}.
\tag{34}
\]
Since \(1-\alpha_l\le\varepsilon_H(l)/h_0\), equations
(23), (33), and (34) prove \(d_C\le d_{\rm target}\).
Every integer and radius here is fixed independently of depth, volume,
coupling, and the later logarithmic length \(L(g)\).

## 8. Complete component matching constants and scope

Use the actual covariance atoms (20)--(21) on Gaussian forest edges,
with the complete Hermite factor \(q_{\rm Holder}e/c_0\). Thus one
may take
\[
 B_{\rm cov}=(q_{\rm Holder}e/c_0)R_E,
 \qquad
 B_{\rm cov}^{\rm root}=(q_{\rm Holder}e/c_0)R_E^{\rm root}.
\tag{35}
\]
Choose
\[
 0<\sigma\le\min\{a_{\rm in}/(8K_N),b_{\rm core}/4\}.
\tag{36}
\]
The coefficient-factorial Gaussian proof, with the finite collars
(19) and actual tail atoms (22), now applies unchanged. For clarity,
its complete sufficient input target is
\[
\begin{split}
 \epsilon_*&=\min\left\{
 \frac\sigma{48B_{\rm cov}},\quad
 \frac\sigma{4S_\sigma},\quad
 \sqrt{\frac\sigma{4S_\sigma B_{\rm cov}^{\rm root}}}\right\},\\
                         u_0&=\epsilon_*/(2K_N).
\end{split}
\tag{37}
\]
The input norm at exponent \(2a_{\rm in}\) must already include
all individual coefficient envelopes, actual strong rank charges,
weak trace charges, and hard charges (29), but not the small new
density cost paid by \(\omega\). If that norm is at most \(u_0\),
the full activity ball of radius \(2u_0\) has a complete connected
normalizing logarithm of norm at most \(\sigma/2\), at exponent
\(\sigma/2\). Its exact marked difference is at most
\[
                     \frac{\sigma K_N}{\epsilon_*}
                                u_{\rm marked}.
\tag{38}
\]
Independent forest Haar variables are integrated inside their exact
activities, before the final logarithm. All original spinor, color,
retained, and original-source coefficients remain. Full declared
supports may create original incompatibilities, but collars and newly
drawn covariance paths do not create new exclusions.

The actual strong-cut hypothesis (25), contour coefficient envelopes,
interacting input norm, and final primitive sum still belong to the
physical component matching. Their constants can now be compared to
one explicit target independent of the blocking depth. This theorem
does not turn those requirements into assumptions of a claimed C12
closure. It also does not identify the exact frozen reference with the
stationary Hessian, change the physical gauge action, discard a
quadratic tail, or divide by a physical retained Pfaffian.
