# Repeated insertions of the full adjoint-overlap Ward breaking

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E08 at E07, E15 and E16.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Input main **eb3609ae8f97c3504457fc18b2e75a049020f294**.
Map 1.9.0, ledger **fa09dbcbf3bb8b77067d9447c0fcdf8374d5b1de**.
Output in [adjoint overlap research](./).

## 1. Required estimate

Use [the six-run path and actual law, §§1–2](overlap_edge_target_dec23.md),
blob **73cfa5305660856a9575bb1f6826729fc9cf01fb**. Keep its
$b=3^j,a=1/(32b),N=32bd$, slowly increasing physical side $d$,
specified logarithmic coupling $\beta=4/g^2$ and
$\beta^{-1/4}\le m\le1$. The physical bare ratio $m/a$ diverges.
Use the positive fermion exponent, original convolution and
$Z_m$, with periodic gauge links, spatially periodic and
temporally antiperiodic spin. Keep every original ordered
equation contact and all fields of [local products §§1–2](overlap_local_products_dec23.md),
including both chiralities. The observed multiplier is an
arbitrary bounded test of finitely many original straight grid
products, smooth where differentiated.

[One breaking (2)](overlap_local_breaking_dec23.md),
blob **b74d26ae56a76480a76241d79d02f5531d94202a**, is controlled
with composite and current spectators. The [pole (2)](overlap_edge_pole_dec23.md)
involving one clover does not determine the product with
a second breaking. Test the original two-equation two-breaking
coefficient for an inverse-square singularity. Then seek a local
expansion with vanishing remainder at **every** fixed number of
breakings in the same law, retaining arbitrary equation, ordinary
gluino, curvature, local gluino product and current spectators.
The order of contact operations, the complete differentiated
kernel and the multiple forces from the convolution must be
accounted for. A path ending on a different path can defeat
a count that treats this encounter as a contact with its endpoint.
Test this possibility before using power counting.

## 2. November source

Use [grading, spinJ and spinJ_inter, lines 32–74](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean#L32-L74)
at blob **aaea3fc5d8732937cb78b2bf3ab4575ca3fae30d**, and
[polar_square, polar_star, overlap and gw, lines 14–65](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L65)
at blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**. For the
[actual adjoint kernel](plaquette_low_mode_count.md) the Hermitian
Wilson gap on the gauge support allows its sign to be defined by
the real signs of its eigenvalues. Squaring gives the identity
and the sign is self-adjoint. Thus the product of grading and
sign is unitary. The massive operator is
$$
 D_m=\tfrac12[(1+m)1+(1-m)\,\mathrm{chir}\,\mathrm{sign}(H)] .
$$
In particular $\|D_m^{-1}\|\le1/m$ on this interval. Since all
adjoint links and spin signs are real, the indicated spinJ
intertwining holds on every shift, then on $H$ and its real
spectral functions. It is preserved by real link derivatives.

Use the [complete breaking (1)](overlap_edge_defect_dec23.md),
with each factor $a^{-1/2}B/g$. Test the common prescription
against its ordered Ward identity. The massless saturation
problem, the unrestricted critical source family and the full
charge algebra remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
