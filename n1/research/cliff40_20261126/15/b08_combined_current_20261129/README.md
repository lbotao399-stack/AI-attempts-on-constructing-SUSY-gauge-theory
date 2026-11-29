# Physical charge blocks and complete ordered-source contacts

29 November 2026, America/New_York. Human operator: Li Botao.
Integration author: ChatGPT, GPT-6 Astra Pro, `/root`.
Scientific authors: `/root/combined_physical` and `/root/combined_transfer`.
Separately tasked nonauthor internal AI reviewer: `/root/combined_acceptance`.
This is internal AI review, not external human refereeing or formal proof certification.

Task `cliff40-15`, [Issue 149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), original Wilson–Majorana B08.3.
Input [PR 216](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/216),
commit `81a376f2a912e78a72fd602c28aadc750c7754f8`,
tree `93b621f0eaaa8e0d330b322ed5701828dfa9018e`.
The separate [PR 215](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/215)
mass lane at `3734fd7bf60dbc9dc1726117697a5f45b7d5882e` is not imported or modified.

**Result.** The whole linked mark has an exact physical charge-block reduction and an exact placement of each ordered gluino source between its two transfer commutators, with all density contacts displayed. These identities hold after the original physical gauge integration. They do not prove the requested signed comparison with the complete separated current. No score increment is claimed.

## 1. Original family and denominator

Throughout,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N.
\tag{1}
\]

All original spatial links, all `6N^3` canonical modes and all `2^(6N^3)` occupations remain. The original periodic gauge boundary condition, antiperiodic temporal fermion boundary condition and final thermal holonomy are retained. The transfer in every charged intermediate product is the full kinematic interacting operator

\[
T=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2}.
\tag{2}
\]

Only complete physical matrix elements are restricted at the outside. The opposite column in every signed pairing is the complete electric-plus-magnetic source. Its denominator is exactly

\[
\boxed{
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
}
\tag{3}
\]

Both thermal arcs, both bond orientations, both coherent source orders and the original one-half average of conjugate source placements are retained. The two coherent source orders and the two conjugate thermal placements are distinct requirements. Electric/magnetic interference remains in (3) and in the numerator.

## 2. The physical block retains charged transfers

The inherited `G(h)` is the unitary action of local spatial gauge transformations. Each integral below uses normalized Haar measure at every original site. The inherited character `chi_n` has dimension `n+1` and spin `n/2`. For an outgoing bond `e=(x,i)`, the exact filters that occur in the physical mark are

\[
\int\!\mathrm dh\,G(h),\qquad
3\int\!\mathrm dh\,\chi_2(h_x)G(h),\qquad
4\int\!\mathrm dh\,\chi_1(h_x)\chi_1(h_{x+e_i})G(h).
\tag{4}
\]

They select, respectively, the physical space, an adjoint charge at the source site, and a fundamental charge at each link endpoint. Every multiplicity in each exact sector remains. The incoming bond `b=(x-e_i,i)` uses its own two endpoints and its original inverse-link order.

In the annihilator order, read the actual operator from right to left: physical input, right commutator, fundamental-pair transfer, left commutator, adjoint return, and density-conjugated gluino row. The explicit equality is [physical equation (4)](physical/complete_physical_charge_blocks.md). It has the original numerical `T_j` inside its auxiliary color trace and the unchanged density around the row.

The creator first makes an adjoint source. A fundamental link acting on it permits

\[
\mathbf2\otimes\mathbf3=\mathbf2\oplus\mathbf4,
\qquad \chi_1\chi_2=\chi_1+\chi_3.
\tag{5}
\]

The spin-three-halves component must be retained until the final physical output is taken. It then vanishes because its product with spin one half contains no singlet. [Physical equations (5)–(8)](physical/complete_physical_charge_blocks.md) prove the precise block equality independently by taking the adjoint of the annihilator identity, keeping `T_j^dagger=-T_j` and both outer physical restrictions.

The two commutators therefore compare different transfer blocks: fundamental-pair against adjoint on one side, and fundamental-pair against physical on the other. [Physical equation (9)](physical/complete_physical_charge_blocks.md) writes both differences explicitly. The uncontracted positive square does not become a positive same-sector square after the ordered source contraction. An extra physical restriction between the charged factors would delete the actual channels rather than estimate them.

## 3. The entire mark has a complete central source

The two commutators admit the following exact representation of the **whole linked mark**, with the original source spinor `b` retained:

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)T_{\chi_a^B}\\
&-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\!\Bigl[T_j\Bigl\{
[U_e,T](vF_m^{\mathrm{can}})^{-1/2}
 vF_m^{\mathrm{can}}[\lambda_b^j(x)]
 (vF_m^{\mathrm{can}})^{-1/2}[T,U_e^{-1}]\\
&\hspace{31mm}-[U_b^{-1},T](vF_m^{\mathrm{can}})^{-1/2}
 vF_m^{\mathrm{can}}[\lambda_b^j(x)]
 (vF_m^{\mathrm{can}})^{-1/2}[T,U_b]
\Bigr\}\Bigr].
\end{aligned}
\tag{6}
\]

All source orders are inside the original complete map `F_m^can[lambda]`. Cancellation of adjacent inverse half densities proves (6) directly from the inherited whole linked factorization. [Physical equation (9a)](physical/complete_physical_charge_blocks.md) places the same fundamental-pair filter from (4) on both sides of this central source **inside the full physical block**. The possible spin-three-halves component of an intermediate vector is removed only by the exact final return, as in (5).

Identifying this true central source with the boundary source would lose the following exact density contacts. For its two canonical constituents separately,

\[
\begin{aligned}
&(vF_m^{\mathrm{can}})^{-1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{1/2}
-(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}\\
&\quad=(vF_m^{\mathrm{can}})^{-1/2}
\left[c_b^j(x),vF_m^{\mathrm{can}}\right]
(vF_m^{\mathrm{can}})^{-1/2},\\[1mm]
&(vF_m^{\mathrm{can}})^{1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{-1/2}
-(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}\\
&\quad=(vF_m^{\mathrm{can}})^{-1/2}
\left[vF_m^{\mathrm{can}},c_b^{j\dagger}(x)\right]
(vF_m^{\mathrm{can}})^{-1/2}.
\end{aligned}
\tag{7}
\]

The bare rows commute with `K`; the conjugated boundary rows generally do not commute with `T`. [The transfer manuscript](transfer/combined_source_contacts.md) gives the exact source-transfer commutators, the two resulting ordered contact identities and the complete original-cut weak pairing. The original four-spinor dictionary is applied to the two constituents separately; its coefficients are not replaced by an unweighted sum of annihilator and creator rows.

The complete expression (6), or its equivalent central-source/contact expansion, is paired against the full current in (3). No charged operator is cycled through a physically restricted trace. No source is moved across a thermal arc. The complete source polynomial and its previously matched four-gluino term remain unchanged. The exact identities use no inverse thermal transfer.

## 4. What the comparison still requires

The exact physical block and the central-source identity are compatible: both retain charged transfers and the same full-density source. Neither turns the mark into a small operator acting on the already formed complete-current column. In particular, the already proved positive-cut moments for that column do not supply an estimate for these different charged transition products and density contacts without a further comparison.

The remaining problem is to control their **combined signed pairing**, including the magnetic complement in (6), relative to (3) at the single prescribed value `beta_N=4 log N`. No ordering of the charged and physical transfer spectra sufficient for that purpose is proved. No cancellation of the complete density contacts with the magnetic term is proved. The previously established scalar bound `3/(8 log N)` still controls only its scalar full-current subtraction.

This packet does not infer positivity of the signed functional, reuse pure Gauss cancellation, estimate unmarked columns independently, or infer a physical bound from a local representation calculation. The full interacting `N=36` integral was not executed.

The original acceptance therefore remains

\[
\boxed{\frac{1011}{25}+0=40.44},\qquad
40.45-40.44=\frac1{100}.
\tag{8}
\]

The requested gap is not a new scoring leaf. The ledger, acceptance criteria, weights and both assessment files remain unchanged. No original numerator sign, admissible mass or controlled-residual construction has been completed by these reductions.

## 5. Verification and review

The [physical checker](physical/verify_complete_physical_charge_blocks.py) evaluates exact SU(2) Haar character filters, both endpoint orientations, the full fundamental-times-adjoint representation and its final return. Its four groups test the charge selection and reject premature deletion of spin three halves. These are exact finite representation audits, not a truncation of the physical transfer.

The [transfer checker](transfer/verify_combined_source_contacts.py) audits the ordered-source identities on a complete finite Fock algebra and checks the original-cut algebra with noncommuting auxiliary gauge data. Its two groups and exact result are recorded in the companion receipt. Together the components supply four plus two equals six new exact check groups. Such fixtures check the identities and the invalid deletions they detect; they do not evaluate the physical gauge integral or prove a uniform relative estimate.

The [separate acceptance review](reviews/distinct_acceptance_review.md) assesses both written proofs, independently replays their declared checks, and freezes the scientific files it reviewed. The [source registry](source_registry.json) pins the inherited scientific and acceptance inputs. The packet runner verifies those inputs, the frozen files and the append-only discussion boundary, and replays the declared checks without repository writes:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_combined_current_20261129/verify_packet.py --replay
```

The hosted workflow checks the submitted pull-request head. Bookkeeping validation remains separate from these finite mathematical checks and from scientific acceptance.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
