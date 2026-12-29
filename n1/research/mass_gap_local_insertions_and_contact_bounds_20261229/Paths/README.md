# Contact estimates for one continuing microscopic row

[Transported paths](PROOF.md) · [Local contacts](LOCAL.md) · [Quarter coefficient](CLOVER.md) · [Source register](SOURCES.tsv) · [Joint audit](../REPLAY.md)

The three notes treat individual source coefficients in the original adjoint-overlap contact expansion.

* **Local labels.** With one physical row and $h$ prescribed unpaired local equations and $j$ prescribed unpaired local ordinary labels, $2h+j\ge9$ suffices for vanishing of the raw term. After removing the contribution of its original numerical pair, $2h+j\ge7$ suffices. LOCAL (L1) gives a sharper estimate when the unpaired set is exact.
* **Nonzero leading coefficient.** In the original local pair, $a_N^3 P_N(Z_NO_3,\xi_h)$ has one quarter of the limiting gauge equation coefficient. The $X,e,f$ readings detect it. The other thirteen give zero at this scale. CLOVER (C1) keeps the three original breaking parts. LOCAL (L6) identifies its multiplier on the retained history. CLOVER (C2) treats a specified linear direct hit even before projection.
* **Transported paths.** PROOF gives a bound on an **individual** designated contact on the original adjoint-overlap history. At fixed retained resolution, even at coincidence, two direct hits on the gauge cubic with a further designated equation path cost $O_\epsilon(a^{3/8-\epsilon})$. Three equation hits with a further designated equation path and ordinary path cost $O_\epsilon(a^{1/4-\epsilon})$. Neither requires a lower physical width on any consumed leg. The sufficient count table in §1 covers the sum over all hit patterns at a fixed designation. Section 6 gives an independent result for small lists, including a triple with one broad leg and two arbitrarily concentrated legs.

The notes assume the cited analytic estimates on the selected trajectory. They prove a sufficient individual limit on a subclass of the historical contacts. Low-incidence concentrated leading moments, the complete original source theorem and the E10.2 decision stay open.

## Proof map

| Step | Pinned analytic input | Work in this packet | Lean coverage |
|---|---|---|---|
| Local unpaired labels | Pairs §§1–4, Near (1)–(5), Complement (1) | Mark the unpaired directions and reconstruct the pure numerical factor from its vacuum reading | [ContactLocal](../XuGap/ContactLocal.lean) checks the block exponents, parity, thresholds and elimination |
| Negative-face coefficient | Curvature (3), Bare §§2–3, Super (7), E2K0, E2Kplus, Moments §2, TwoFaces §2 | A weighted fourfold torus sum reduces to a one-dimensional moment. Transfer the joint readings including shifted leaves | [ContactClover](../XuGap/ContactClover.lean) proves the identity after reflections. [ContactRoots](../XuGap/ContactRoots.lean) evaluates both moments from a phase shift. [ContactSymbol](../XuGap/ContactSymbol.lean) checks the displacement phase, bond contraction and reflections |
| Exact designation | Near (1)–(8), WardLimits §§1–3 | Keep unpaired directions on their fine sites, including the inverse and whole current test | [ContactDesignations](../XuGap/ContactDesignations.lean) proves scalar identities on one polarized record |
| Weighted comparison | Complete (1), Ordinary §1, Complement §§1–2 | Put the entire product of genuine assigned-path squared norms inside one positive reading | [ContactPairing](../XuGap/ContactPairing.lean) proves the integral inequality from the pointwise positive expansion |
| Actual signed path estimate | Column §5, Retained (7), Endpoint §§1–2, Passage (1), Short §2, Count §§1–2, CPaths §§1–3 | Check numeric output factors at excluded windows, then count all vertices with at least $3/8$ per path | [ContactWitness](../XuGap/ContactWitness.lean) checks component inequalities, credits and the exact integer test |
| Physical insertions | Super (9), (9a), Modulus (3), Force §2, Triple (3), Near (6) | Restore all zero- through three-hit patterns and their actual residual centered slots | [ContactLimit](../XuGap/ContactLimit.lean) sums scaled assignment bounds and proves convergence |
| Width estimates | Table §4, LocalTriples (5), Triple (1)–(8), Complement (2) | Keep the shorter partial columns under their true counting norms and sum across the largest width | [ContactWidth](../XuGap/ContactWidth.lean) verifies shell counting, the tie rule and geometric transfer |
| Endpoint and ray-free cases | Square-summable data and the preceding estimates | Fixed critical tails vanish. Grid-only lists have stronger thresholds | [ContactTail](../XuGap/ContactTail.lean) proves the truncation argument, normalized critical sum and grid arithmetic |

The gauge estimates, geometric path replacement, signed coefficient extraction and the application of the cited physical results are mathematical arguments in the notes. Lean checks their stated reductions and no physical source has been declared as an axiom.

## Scope compared with prior work

* Ledger lines 52389–52397 give the three clauses and scope boundary. Map §§1–4 describes a request for a scope decision. EveryWeight §§2–4 and All §§3–4 give completed-product results on their stated domains. WardLimits lines 204–346 treats the completed mask and explains the fixed-event order. The open task concerns separate contacts.
* Historical lines 30–47 and Finite §§1–4 identify the old $C a^2$ envelope restriction. Direct §3 charges the full site sum of a prescribed output column at fixed width. Nearest §§2–4 bounds mixed direct records via the nearest-coordinate graph. Jet §§3–5 treats the highest Taylor actions. LocalTriples (9) treats raw triples containing a local column. This packet obtains extra powers for unconsumed path assignments from the square of the **summed** output path row and covers a broad leg with no local column. It does not use an even-sector homogeneous decay of order four. See Erratum §1.
