# One-flavor restriction before and after a Wilson block

Use the paired Berezin orientation of [the November QCD source](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Berezin.lean) and the two real Grassmann fields $\xi,\eta$ in the [oriented change of variables](november_qcd_spectator_saturation.md). Fix the physical compact links and the original spin seam. The other five flavors have already been saturated. Let $E$ be the eliminated components, consisting of complete spin blocks in the packet order, and $R$ the retained components. Write $k=|E|$. Then $4\mid k$, and the charge matrix $C$ preserves the split. For a polynomial $Y$ in the active Dirac coordinates let $[\xi_{E,\rm top}]$ extract the coefficient after moving the ordered eliminated product to the left.

## Exact coefficient map

Set $\eta=0$ **before** integrating. Each $\psi$ becomes $\xi/\sqrt2$ and each bar coordinate becomes a single signed $\xi/\sqrt2$ in the charge-conjugate slot. For a homogeneous degree-$q$ polynomial the donor's blade coefficient norm obeys
$$
 \|Y(\xi,0)\|_1\le 2^{-q/2}\|Y\|_1 .
$$
The [Lean extension](MajoranaRestriction.lean) proves this bound for any assignment of labels, including coincident labels, and coefficients of modulus $1/\sqrt2$. Its proof expands each blade using the donor's own orientation and applies submultiplicativity.

For a retained blade indexed by $L\subset R$ of degree $q$, consider its coefficient in $[\xi_{E,\rm top}]Y(\xi,0)$. A contributing input must use exactly one of the two Dirac coordinates for each component in $E\cup L$, and neither for every other component. A double occupancy wedges to zero. The row has $2^{k+q}$ entries of modulus $2^{-(k+q)/2}$ and shares no column with another row. Hence the coefficient map times its Hermitian adjoint is the identity. Its sharp operator norm on coefficient $\ell^2$ is one. On input degree $k+q$, the sharp $\ell^1$ norm is $2^{-(k+q)/2}$ for $0\le q\le |R|$; a single contributing blade attains it. Dividing by $\operatorname{Pf}(C_E)$ leaves both norms unchanged. For each fixed patch this preserves all retained marked coefficients, also at zero Pfaffian.

## The ordinary donor marginal

Put $D$ equal to the one-flavor adjoint Wilson matrix and keep the two real fields in separate factors. Take any physical insertion in $\xi$, with gauge-dependent coefficients allowed. The exponent splits exactly into $-\xi^TCD\xi/2-\eta^TCD\eta/2$. In the ordinary donor marginal, integrate both eliminated real fields and set only $\eta_R=0$ afterwards. All cross terms in the spectator quadratic that contain a retained spectator drop out. Relative to the oriented single-Majorana marginal the remaining factor is exactly
$$
 \frac{[\eta_{E,\rm top}]\exp[-\eta_E^T(CD)_{EE}\eta_E/2]}
      {\operatorname{Pf}(C_E)}
 =\frac{\operatorname{Pf}(-(CD)_{EE})}{\operatorname{Pf}(C_E)} .
$$
Indeed the paired Dirac top form transforms with coefficient $\det C_E$ and the physical Majorana marginal divides by $\operatorname{Pf}(C_E)$. At a singular eliminated block the extra factor vanishes. For example, at zero quadratic form, inserting the entire $\xi_E$ blade still gives a nonzero physical marginal.

For an arbitrary donor polynomial, insert $\operatorname{Pf}(C_E)\eta_{E,\rm top}$ *before* its paired partial Berezin integral. Every summand with another $\eta_E$ vanishes. Setting $\eta_R=0$ then gives exactly $[\xi_{E,\rm top}]Y(\xi,0)/\operatorname{Pf}(C_E)$, with no inverse. If further patches are eliminated after this full restriction, use single-Majorana extraction on those patches. Equivalently leave their two donor coordinates in place until their own oriented spectator insertion. For two disjoint patches the shuffle of their ordered components gives the same sign in the top form and in the charge Pfaffian, so it cancels in the oriented marginal. This distinction applies to the [published Schur formula with insertions](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean).

The coefficient estimates precede division by the interacting signed gauge integral. B08 still requires a bound relative to that integral on a common mass trajectory with the Ward and contact insertions. A different spin seam can change the conditional weight in either direction even at zero Wilson action. [Flat-field calculation](flat_seam_review.md)
