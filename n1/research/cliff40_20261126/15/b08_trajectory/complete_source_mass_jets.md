# Complete compact source mass derivatives in the original forest block

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, agent `/root/b08_source_domain`.
Task: Issue149 / `cliff40-15`, Wilson–Majorana, B08/C15 interface.
The live Issues104 and149 were read; their criteria and owners are unchanged.
This is a deterministic supplier for the actual bare block. It does not
assert the interacting critical trajectory or normalized physical source
admission. No projection or deletion of any field or source is used.

The complete mass-insertion and normalized differentiation identities are
existing inputs, not claimed as new. At main
`aac65b7e7e20d09d761487254c62fb962c06301c`, see
`n1/research/stage45_20261124/mass/complete_mass_response.md`
(Git blob `859a71d8eee3431494a4d19118f40ade409e2609`) and
`n1/research/stage41_ward_20261124/mass_marks/complete_mass_mark_bounds.md`
(Git blob `be6aca4101d45a3e0580ba484cd4b27219efadf1`).
The contribution here is their explicit volume-independent connected
compact-atom prices, same-exterior marked locality, the full analytic
mass-displacement bound at an unchanged support exponent, and spatial
derivative envelopes without a convolution loss.

## 1. Exact inputs and geometry

Use PR53 at immutable commit
`dd8b8f0bfa02826bef7d94f874f9f5609e1be24b`, specifically:

* `n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md`,
  Git blob `26922ad399eb3af3e6b6218646b56d5688234a32`;
* its companion `global_compact_sources_and_surgery.md`,
  Git blob `e41927593f558cfb36b433cc26692d759b018342`;
* `n1/research/stage40_followup_20261124/quartic/complete_compact_quartic.md`,
  Git blob `c428aceae088a078e41fa41fa555a8aead83b132`;
* `n1/research/stage40_followup_20261124/quartic/finite_range_whitening_and_actual_law.md`,
  Git blob `6acfb3b93f7eb81027cc1a3a44627203b7ce51e5`.
* `n1/research/stage30_20261124/wilson/fine/gap_and_locality.md`,
  Git blob `7c673e29fe984e0714495bbea9691dc089ea9be0`;
* `n1/research/october_ym_majorana_20261124/wilson/mass_root/one_step_mass.md`,
  Git blob `85e68972e77c939b29108a3137c704b42b267049`.

All constants below retain these sources' definitions. In particular,
`a,s` are the fixed positive connected-support exponent and compact
coefficient radius; `row` is the larger of the complete row and column
atom sums; `root` sums all matrix endpoints whose connected atom support
contains a fixed fine site. Their definitions include the supremum over
every compact center, all Taylor coefficients, and the support weight.
The actual forest average is constant in the integrated forest variables,
has all 81 fine sites per cell, and has coefficient `1/9` at each site.
The mass cap remains `|m|<=1/2592`; the lifted inverse is the full

\[
G=(D_W(m)+Q^\dagger Q)^{-1}.
\tag{1}
\]

The proof uses the **forest** gap and compact atoms from these sources.
It does not insert the different raw shortest-path average or the
`108` inverse bound of PR166 into this conditional law.

The prior inverse theorem already supplies, with its unchanged `B_16,V_N`,

\[
\operatorname{row}(G)\le\frac{32}{11}B_{16},\qquad
\operatorname{root}(G)\le\frac{384}{121}V_N B_{16}.
\tag{2}
\]

Its product inequalities are

\[
\begin{aligned}
\operatorname{row}(AB)&\le\operatorname{row}(A)\operatorname{row}(B),\\
\operatorname{root}(AB)&\le\operatorname{root}(A)\operatorname{row}(B)
+\operatorname{row}(A)\operatorname{root}(B).
\end{aligned}
\tag{3}
\]

Every product support is the full connected union joined at its summed
matrix endpoint. Nothing in (3) replaces a separately maximized compact
atom sum by a supremum of its total.

## 2. All mass derivatives have complete local atoms

Mass differentiation is at fixed original compact fields, original
fermion variables and original source coordinates. Since
`partial_m(D_W+Q^dagger Q)=1`, the inverse identity gives, for every
integer `n>=1`,

\[
\partial_m^nG=(-1)^n n!G^{n+1}.
\tag{4}
\]

For `n=1`, multiply the differentiated identity
`(D_W+Q^dagger Q)G=1` on the left by `G`. Differentiating the right side
of (4) inserts `-G^2` in each of its `n+1` factors; all factors are
powers of the same `G`, giving the factor `n+1`. This proves (4)
without any eigenvector expansion.

Apply (3) repeatedly to the full atom series. For every `n>=0`,

\[
\boxed{\begin{aligned}
\operatorname{row}(\partial_m^nG)
&\le n!\operatorname{row}(G)^{n+1},\\
\operatorname{root}(\partial_m^nG)
&\le n!(n+1)\operatorname{root}(G)\operatorname{row}(G)^n.
\end{aligned}}
\tag{5}
\]

The `n+1` factor counts every possible rooted factor in the complete
product. Absolute convergence of the prior atom series and (3) justify
the rearrangement. This constructs local atoms for the derivative
directly; it does not require a termwise derivative of an independently
chosen real-part decomposition of the logarithm.

For the normalized lifted Pfaffian
`W_f=Pf(C(D_W+Q^dagger Q))/Pf(C)`, the existing accretive logarithm
branch gives

\[
\partial_m^n\log\mathcal W_f
=\frac{(-1)^{n-1}(n-1)!}{2}\operatorname{Tr}G^n,
\qquad n\ge1.
\tag{6}
\]

The complete trace of each twelve-dimensional diagonal block costs at
most twelve. Taking its trace closes its connected support. Therefore

\[
\boxed{
\operatorname{root}(\partial_m^n\log\mathcal W_f)
\le6n!\operatorname{root}(G)\operatorname{row}(G)^{n-1}.}
\tag{7}
\]

In particular the full scalar mass score `Tr G/2` has rooted price
`6 root(G)`. Its unrooted trace is extensive; (7) never asserts a
volume-independent bound on the complete trace as a scalar number.
All winding contributions and all twelve spin/color rows remain.

## 3. All three original source kernels and every mass mark

The existing complete source formula uses

\[
\begin{aligned}
D_{\rm out}&=3\mathbf1-3QGQ^\dagger,\\
q_2&=-\frac12\chi^TCD_{\rm out}\chi
+\sqrt3\,\eta^TFGQ^\dagger\chi
-\frac12\eta^TFGC^{-1}F^T\eta.
\end{aligned}
\tag{8}
\]

Here `F` is exactly the canonical original source map in the forest
frame, namely its actual endpoint Haar rotations. It is independent of
the original bare mass. It is not an averaged source map. The entire
fixed-background density is

\[
\rho_U=3^{-6V_c}\mathcal W_f e^{q_2}.
\tag{9}
\]

An additional specified noncanonical source-row family requires its
own row, column and rooted support prices, exactly as in the cited
source theorem; the displayed constants do not cover arbitrary rows.
Its full exponential is retained. Formula (8) describes its exact
logarithm before compact integration, not a finite-degree replacement
of (9) or of the later gauge-averaged logarithm.

For every `n>=1`, (4) gives exactly

\[
\begin{aligned}
\partial_m^nD_{\rm out}&=3(-1)^{n+1}n!QG^{n+1}Q^\dagger,\\
\partial_m^n q_2
={}&\frac32(-1)^n n!\chi^TCQG^{n+1}Q^\dagger\chi\\
&+\sqrt3(-1)^n n!\eta^TFG^{n+1}Q^\dagger\chi\\
&-\frac12(-1)^n n!\eta^TFG^{n+1}C^{-1}F^T\eta.
\end{aligned}
\tag{10}
\]

All signs in (10), including the original-original contact, follow
from the same single inverse identity. Source rows are not
differentiated after silently changing their reference.

The companion source proof gives `row(Q),root(Q)<=9 exp(81a)` and
the same bounds for `Q^dagger`. Thus (3) and (5) give

\[
\boxed{\begin{aligned}
\operatorname{root}(\partial_m^nD_{\rm out})
&\le243e^{162a}n!\Big[(n+1)\operatorname{root}(G)
\operatorname{row}(G)^n+2\operatorname{row}(G)^{n+1}\Big],\\
\operatorname{root}(\partial_m^n(GQ^\dagger))
&\le9e^{81a}n!\Big[(n+1)\operatorname{root}(G)
\operatorname{row}(G)^n+\operatorname{row}(G)^{n+1}\Big],\\
\operatorname{root}(\partial_m^n(GC^{-1}))
&\le n!(n+1)\operatorname{root}(G)\operatorname{row}(G)^n.
\end{aligned}}
\tag{11}
\]

`C^{-1}` acts unitarily on its already present endpoint and adds no
support. The two additional terms in the first line of (11) pay both
possible rooted `Q` factors. Omitting them would lose dependence on
the original complete cell supports.

Use the original positive retained radius `h` and original source
radius `r_eta`. The inherited compact coefficient costs of the
endpoint rotations are `exp(3s)` and `exp(6s)`. The full quadratic
coefficient norm consequently satisfies

\[
\boxed{\begin{aligned}
\operatorname{root}(\partial_m^nq_2;h,r_\eta)
\le{}&72h^2\,243e^{162a}n!
\Big[(n+1)\operatorname{root}(G)\operatorname{row}(G)^n
+2\operatorname{row}(G)^{n+1}\Big]\\
&+144\sqrt3\,hr_\eta e^{3s}\,9e^{81a}n!
\Big[(n+1)\operatorname{root}(G)\operatorname{row}(G)^n
+\operatorname{row}(G)^{n+1}\Big]\\
&+72r_\eta^2e^{6s}n!(n+1)
\operatorname{root}(G)\operatorname{row}(G)^n.
\end{aligned}}
\tag{12}
\]

The factors `72` and `144` are the original full block coefficient
conversion, including both spinor and adjoint-color labels. No claim
of smallness is attached to these finite constants. No radius is
shrunk or generator omitted in (12).

In the notation `J_2` of the compact quartic proof, its differentiated
supplier is (12) at `n=1`. The additional scalar score supplier is
(7) at `n=1`. They are uniform in every compact fine field, every
coarse field and all compatible periods before the gauge integration.

### 3.1 Spatial mass derivatives without a convolution loss

Retain the original fine gap proof's `M=2592` and
`lambda=1/(512M)`. Its section5 proves, for every real one-Lipschitz
site function `f`,

\[
\|e^{\lambda f}G e^{-\lambda f}\|\le4M.
\tag{12a}
\]

Similarity respects multiplication. Consequently its entire matrix
powers obey

\[
\|e^{\lambda f}G^{n+1}e^{-\lambda f}\|
\le(4M)^{n+1}.
\tag{12b}
\]

The bound does not sum an unweighted intervening site and therefore
does not spend any spatial decay exponent. A row of `Q` has norm one
and support within eight fine edges of its coarse root. The complete
retained blocks consequently satisfy

\[
\begin{aligned}
\|D_{\rm out}(x,y)\|
&\le3\mathbf1_{x=y}
+12Me^{16\lambda}e^{-\lambda\operatorname{dist}(x,y)},\\
\|\partial_m^nD_{\rm out}(x,y)\|
&\le3n!(4M)^{n+1}e^{16\lambda}
e^{-\lambda\operatorname{dist}(x,y)},\qquad n\ge1.
\end{aligned}
\tag{12c}
\]

In forest variables, a nonforest link derivative leaves `Q` fixed
and changes the two hopping orientations with total norm at most
four. The exact derivative of the full inverse power is

\[
\partial_eG^{n+1}
=-\sum_{r=0}^{n}G^{r+1}(\partial_eD_W)G^{n+1-r}.
\tag{12d}
\]

Use (12b) on each side of the local hopping insertion. Both `Q`
root offsets and the two link endpoints are paid by the same
conservative `exp(20 lambda)` used in the compact quartic proof.
Its unchanged `A_D=192M^2 exp(20 lambda)` therefore gives

\[
\|\partial_e\partial_m^n D_{\rm out}(x,y)\|
\le n!(n+1)(4M)^n A_D
e^{-\lambda[\operatorname{dist}(x,e)+\operatorname{dist}(y,e)]},
\qquad n\ge0.
\tag{12e}
\]

Indeed each term costs
`3 n! times 4 times (4M)^(n+2) exp(20 lambda)`;
there are exactly `n+1` terms, giving (12e).
This is the full twelve-dimensional spin/color block norm.

At each fixed mass, use the actual-law change
`u=v+g T_N phi`, with its existing weighted column sum `B_T`, and
`beta=min(lambda,eta/2)` as in the compact quartic proof. Its same
column convolution now gives

\[
\boxed{
\|\partial_{\phi_i}\partial_m^n
(v_x^TCD_{\rm out}v_y)\|
\le g\,n!(n+1)(4M)^n A_D B_T
e^{-\beta[\operatorname{dist}(x,i)+\operatorname{dist}(y,i)]}
\|v_x\|\|v_y\|.}
\tag{12f}
\]

The mass derivatives in (12f) are taken first at fixed original
compact links; `v,T_N` are only used afterwards to estimate that
function at a fixed mass. Thus no derivative of a mass-dependent
coordinate change has been silently discarded. Real hybrid fields
remain compact after exponentiation, so these estimates apply on
the full replica domain, not only its small-field region.

For the complete diagonal inverse entry, the one-step mass proof's
`A_G=128M^2 exp(4 lambda)` analogously gives

\[
\|\partial_{\phi_i}\partial_m^n G(z,z)\|
\le g\,n!(n+1)(4M)^n A_G B_T
e^{-2\beta\operatorname{dist}(z,i)}.
\tag{12g}
\]

The source constants `A_D,A_G,B_T,beta` and all their hypotheses are
unchanged. At `n=1`, (12f) pays the gradient of the differentiated
Schur coefficient by exactly `8M` times its prior gradient price.

## 4. Complete same-exterior locality survives all mass marks

Use the exact source theorem's changed link sets `I,J`, the same
unchanged exterior and the same orbit variables. For `n>=1`, define
`root(partial_m^n log rho;h,r_eta)` by the sum of the right sides of
(7) and (12). The scalar `-6V_c log3` in (9) is retained and its mass
derivative vanishes exactly.

Every constructed atom of `partial_m^n log rho` has a connected
support containing all of its original marked endpoints. An atom
missing the changed links is equal on both configurations and cancels.
An atom surviving the double alternating difference meets both sets.
The original support argument therefore gives

\[
\boxed{\begin{aligned}
\|\partial_m^n\log\rho_U-
\partial_m^n\log\rho_{U'}\|_{h,r_\eta}
&\le2|I|\operatorname{root}(\partial_m^n\log\rho;h,r_\eta),\\
\|\Delta_I\Delta_J\partial_m^n\log\rho\|_{h,r_\eta}
&\le4\min\{|I|,|J|\}
\operatorname{root}(\partial_m^n\log\rho;h,r_\eta)
e^{-a(\operatorname{dist}(I,J)+1)}.
\end{aligned}}
\tag{13}
\]

The result is uniform on arbitrarily rough common exteriors. It does
not bound their probability or a normalized gauge covariance. The
complete source exponential in the density ratio is still the
exponential of these exact logarithmic differences.

## 5. A complete analytic mass displacement with the same support exponent

Let `delta` be a complex scalar mass displacement satisfying

\[
|\delta|\operatorname{row}(G)<1.
\tag{14}
\]

The convergent inverse series and the actual Pfaffian logarithm give

\[
\begin{aligned}
G(m+\delta)&=\sum_{n=0}^{\infty}(-\delta)^nG(m)^{n+1},\\
\log\mathcal W_f(m+\delta)-\log\mathcal W_f(m)
&=\frac12\sum_{n=1}^{\infty}
\frac{(-1)^{n-1}\delta^n}{n}\operatorname{Tr}G(m)^n.
\end{aligned}
\tag{15}
\]

Every complete long atom remains. Summing (5) and (7) exactly yields

\[
\boxed{\begin{aligned}
\operatorname{row}(G(m+\delta)-G(m))
&\le\frac{|\delta|\operatorname{row}(G)^2}
{1-|\delta|\operatorname{row}(G)},\\
\operatorname{root}(G(m+\delta)-G(m))
&\le\operatorname{root}(G)
\left[\frac1{(1-|\delta|\operatorname{row}(G))^2}-1\right],\\
\operatorname{root}(\log\mathcal W_f(m+\delta)
-\log\mathcal W_f(m))
&\le\frac{6|\delta|\operatorname{root}(G)}
{1-|\delta|\operatorname{row}(G)}.
\end{aligned}}
\tag{16}
\]

The scalar branch in (15) agrees with the original normalized
Pfaffian at `delta=0` and continues it in this disk. The complete
source displacement is bounded explicitly by

\[
\begin{aligned}
&\operatorname{root}(q_2(m+\delta)-q_2(m);h,r_\eta)\\
&\le72h^2\,243e^{162a}
\left\{\operatorname{root}(G)
\left[\frac1{(1-|\delta|\operatorname{row}(G))^2}-1\right]
+\frac{2|\delta|\operatorname{row}(G)^2}
{1-|\delta|\operatorname{row}(G)}\right\}\\
&\quad+144\sqrt3\,hr_\eta e^{3s}\,9e^{81a}
\left\{\operatorname{root}(G)
\left[\frac1{(1-|\delta|\operatorname{row}(G))^2}-1\right]
+\frac{|\delta|\operatorname{row}(G)^2}
{1-|\delta|\operatorname{row}(G)}\right\}\\
&\quad+72r_\eta^2e^{6s}\operatorname{root}(G)
\left[\frac1{(1-|\delta|\operatorname{row}(G))^2}-1\right].
\end{aligned}
\tag{16a}
\]

Adding the last line of (16) bounds the full logarithmic density
displacement, including its scalar. All complete source degrees in
`rho(m+delta)/rho(m)` remain the full exponential of its scalar and
quadratic logarithm; no physical inverse is introduced.

The original bound (2) gives the explicit sufficient disk

\[
|\delta|<\frac{11}{32B_{16}}.
\tag{17}
\]

This is a compact-atom mass disk in the original norm. Its existence
does not show that the generated critical mass displacement fits
inside it. In particular, (17) must not be substituted for a proof
of the size of the actual generated compensator.

## 6. What the actual normalized derivative still requires

In the existing positive lifted scalar law, the exact normalized
identity is

\[
\partial_m\log\mathbb E_m e^{q_2}
=\frac{\mathbb E_m[(\partial_mq_2)e^{q_2}]}
{\mathbb E_m e^{q_2}}
+\frac{\mathbb E_m[(\operatorname{Tr}G/2)e^{q_2}]}
{\mathbb E_m e^{q_2}}
-\mathbb E_m(\operatorname{Tr}G/2).
\tag{18}
\]

Equation (18) is differentiated at fixed original compact links and
fixed coarse field. The Wilson gauge weight and each complete normalized
gauge kernel are independent of this bare mass, so their mass score is
zero; the lifted Pfaffian supplies exactly `Tr G/2`. A mass-dependent
stationary coordinate or whitening matrix may be chosen separately at
each real mass for estimating (18). It must not be held fixed as a
physical coordinate change inside its derivation. A derivative along
fixed output coupling needs the additional coupled parameter response.

The denominator in (18) is invertible in the complete finite exterior
algebra because its scalar coefficient is one. That algebraic fact
is distinct from a lower bound for the signed physical partition
after integrating all retained Majorana coordinates.

Equations (7),(12),(13) supply deterministic complete local prices
for every mass mark in (18), with the original source rotations,
contacts and compact exteriors. Bounding its connected logarithm
requires the actual gauge connected estimates; repeated interacting
output membership remains an additional theorem. No complete B08
claim follows from this supplier alone.

## Verification and review scope

`verify_complete_source_mass_jets.py` checks exact inverse and scalar
mass derivative identities on a nonnormal charge-compatible complete
finite matrix fixture, complete full-source Gaussian coefficients,
contact negative controls, the root-placement factors, and the
closed generating sums. It is a finite algebra check, not a lattice
trajectory certificate. The analytic proof above establishes the
uniform bound from pinned compact-atom inputs. A separately attributed
internal AI review is required before integration.
