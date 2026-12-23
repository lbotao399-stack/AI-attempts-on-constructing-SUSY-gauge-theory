# Repeated insertions of the complete Wilson supersymmetry breaking

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E08
at E07, E15 and E16. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC.
Input main **eb3609ae8f97c3504457fc18b2e75a049020f294**.
Map 1.9.0 [ledger](../../milestones/ledger.json) at blob
**fa09dbcbf3bb8b77067d9447c0fcdf8374d5b1de**.
Output in [November Majorana transfer](./).

## 1. Question

[One insertion (2)](wilson_local_breaking_dec23.md),
blob **0a973ad2c2f5f9cb8b3b1af0c507c2df6dcf3bb0**, gives a small
remainder after local corrections. [The earlier multiple insertion
bound (1)–(3)](wilson_critical_products_dec21.md) retains the
signed thermal transfer and the [saturated formula (1)](wilson_equation_current_limit_dec23.md)
computes any number of three-hit vertices. Neither estimates the
product when two distinct breakings each have just one equation
partner and can still exchange fermions. The single-insertion
[residue (2)](wilson_joint_current_pole_dec23.md) allows a real
pole in that product.

Test the physical product with **two equations and two breakings**
before any breaking counterterms and determine whether its
inverse-square singularity is nonzero. For every fixed number of
complete breakings seek a single expansion into local contacts
plus a vanishing distributional remainder, with arbitrary fixed
numbers of the original elementary, composite and current
spectators. Include every intervertex contraction and every
overlap of the contact sets. Check compatibility with the original
Ward identity and with adjoining the breakings in either order.
An estimate of a product of separately integrated coefficients
would omit the common gauge fluctuations.

Use [the original law and mass interval](wilson_current_products_target_dec23.md),
blob **fff804a7bdfc2c18b804ea8bfade4ddb8fba6ecf**, without changing
the signed denominator, temporal antiperiod or spatial periods.
Thus $b=3^{5j},N=36\cdot3^{6j},a=(36b)^{-1},\beta=4/g^2=4\log N$,
$-\alpha_* g^2+(C_*+1)g^{2+4/29}\le m\le0$. Use $Z_1$, the
negative Majorana exponent, all six planes, time-last paths and
the terminal Fourier weights $\mathcal A_s$ of the cited target.
All odd variables have the original charge divisor. Keep the
original equation correction at every order. Use
[the bare Ward identity (15)–(22)](../stage30_20261124/wilson/ward/current_and_ward.md)
and [the local polynomial and field weights](wilson_local_products_dec23.md).
Insert a breaking by $a^{-1/2}B/g$ with its own site sum.

## 2. Source and tests of the proof

The [November Wilson frame, lap_factor, lap_nonneg and diff_skew,
lines 20–60](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L60),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**, use unitarity
including the seam. In this application each shift acts by an
orthogonal color matrix, a site permutation and a real spin sign.
The spin matrices act on a different factor. Expanding
$(1-T)^\dagger(1-T)/2$ therefore gives the Hermitian part of
one Wilson increment. At $m=0$ this controls a singular-value
count through the heat kernel, with the signed gap used only
on its proved good set. Use the [November grading and spinJ
identities, lines 32–74](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean#L32-L74),
blob **aaea3fc5d8732937cb78b2bf3ab4575ca3fae30d**, by deriving the
antilinear operation in the actual Wilson charge frame. Keep
the two-copy spin test within the single Majorana integral.

Specifically check that the cubic terms do not cancel the tested
pole, that the new counterterms have vanishing physical range
relative to the specified external paths, and that charge
transpose and exterior signs survive multiple insertions. Retain
the original thermal normalization even on exceptional fields.
This domain stops before the unknown critical mass. The
renormalized critical Ward insertion, stress tensor and full
supersymmetry algebra remain separate questions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
