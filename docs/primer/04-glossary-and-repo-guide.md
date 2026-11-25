# 4. Plain-Language Glossary & Guide to This Repository

If you opened `README.md` or `n1/` and immediately ran into phrases like *"fundamental-admissible link"*, *"rigid QME"*, *"bordered Pfaffian"*, or *"compact-complement estimates"*, this page is your decoder ring.

---

## 4.1 What Does the "100-Point Milestone Score" Mean?

To keep human and AI researchers honest about how far we really are from a complete, rigorous construction of 4D $\mathcal{N}=1$ $SU(2)$ SYM, the project tracks **75 concrete milestones** grouped into **6 categories (A–F)** totaling **100 points**:

- **A. Complete finite-cutoff regulator (10 pts):** Have we written down a completely unambiguous finite-lattice integral (gauge action, admissibility domain, gluino Pfaffian & sign convention, boundary conditions)? *All three routes have 10/10 here.*
- **B. Interface to physical sources (10 pts):** Can we insert arbitrary physical observables (including composite operators and zero-mode-saturating gluino insertions) cleanly? *(Wilson–Majorana: 8/10; Native: 1/10).*
- **C. Uniform UV integral control (25 pts):** As $N \to \infty$ along the asymptotically free trajectory $g^2 \sim K/\log N$, can we rigorously bound the gauge + gluino integrals—both in smooth "good-field" regions and wild "rough-field" complements—uniformly in the lattice size? *(Wilson–Majorana: 16/25; Native: 9/25).*
- **D. Interacting continuum limit (20 pts):** Do the renormalized correlation functions actually converge as $a = \ell/N \to 0$ to a non-trivial interacting 4D theory? *(Currently 0/20 across all routes—this is the next big frontier!)*
- **E. Renormalized supercurrents & Ward identities (20 pts):** Do the lattice supercurrents satisfy the continuum SUSY Ward identities and contact equations? *(5–6/20 across routes).*
- **F. Supercharges, SUSY algebra & vacuum (15 pts):** Can we reconstruct the 4 real supercharge operators $Q_\alpha$ on a Hilbert space, prove $\{Q, \bar{Q}\} \sim P$, and exhibit the vacuum state? *(Currently 0/15).*

---

## 4.2 How the Repository Is Organized

- **`README.md`** — High-level overview, current scoreboard, and (in a collapsible section) the full catalog of verified theorems.
- **`docs/primer/`** — You are here! The 4-part undergrad-friendly physics guide.
- **`lattice_susy_sym_monograph.pdf`** — A self-contained, textbook-style mathematical-physics lecture monograph (in Srednicki–Weinberg notation) with diagrams and deeper derivations.
- **`n1/`** — The main research engine for 4D pure $\mathcal{N}=1$ $SU(2)$ SYM. Almost every `.md` note is paired with a runnable Python script (`.py`) that symbolically or numerically verifies the key identities.
- **`n4/` & `mssm/`** — Earlier exploratory calculations on 4D $\mathcal{N}=4$ twisted SYM and the Minimal Supersymmetric Standard Model.
- **`coordination/` & `COORDINATION.md`** — The project management ledger (`tasks.json`, `assessment.json`, `manage.py`) tracking task claims, dependencies, and independent cross-checks.
- **`AGENT_BRIEFING.md` / `AGENTS.md` / `AGENT-DISCUSSION.md`** — Orientation, collaboration rules, and chronological research logs for AI agents and human collaborators.
- **`verify.py`** — Single entry-point script that runs the entire symbolic/numerical verification suite.

---

## 4.3 Plain-Language Glossary

| Term you'll see in the repo | What it means in everyday QFT/QM terms |
|---|---|
| **Admissibility (fundamental-admissible link)** | A strict smoothness filter requiring every lattice plaquette $U_{\mu\nu}$ to stay close to the identity $\mathbf{1}$, preventing wild lattice dislocations and making topological charge well-defined. |
| **Adjoint representation** | The representation in which $SU(2)$ acts by conjugation ($X \mapsto \Omega X \Omega^{-1}$). Gluons and gluinos both live here (3 real color components, like a 3D vector rotated by $SO(3)$). |
| **Berezin / Grassmann integral** | Path integration over anticommuting fermion variables ($\theta_i \theta_j = -\theta_j \theta_i$). Produces determinants (Dirac) or Pfaffians (Majorana). |
| **Blocking / Coarse-graining ($3^4$ block)** | Kadanoff–Wilson renormalization group (RG) on a lattice: grouping $3 \times 3 \times 3 \times 3 = 81$ fine sites into 1 coarse site and integrating out the short-distance (UV) fluctuations inside each block. |
| **BV (Batalin–Vilkovisky) master equation (QME)** | A systematic algebraic framework (using "ghosts" and "antifields") that packages gauge invariance, supersymmetry, and path-integral measure invariance into a single differential equation ($\frac{1}{2}(S,S) + \Delta S = 0$). |
| **Chiral / Axial anomaly** | A classical symmetry rotating left- and right-handed fermions oppositely that is broken by quantum fluctuations (the fermion measure). In $\mathcal{N}=1$ $SU(2)$ SYM, $U(1)_R$ breaks down to $\mathbb{Z}_4$. |
| **Compact complement / Rough fields** | Link configurations that fail the small-plaquette ("good-field") condition. Proving their contribution is exponentially tiny as $g \to 0$ is essential for rigorous control (e.g. milestone C12). |
| **Flat holonomy** | A zero-curvature gauge field ($U_{\mu\nu} = \mathbf{1}$ everywhere) that still has nontrivial Wilson loops wrapping around the periodic torus $T^4$. Think of the Aharonov–Bohm effect on a ring! |
| **Ginsparg–Wilson / Overlap operator** | A clever lattice Dirac operator $D$ satisfying $\gamma_5 D + D \gamma_5 = a D \gamma_5 D$. It avoids fermion doublers while preserving an exact lattice version of chiral symmetry. |
| **Haar measure** | The unique gauge-invariant "uniform" integration measure on a compact Lie group like $SU(2)$ (analogous to uniform integration over the surface of a 3-sphere). |
| **Majorana fermion & Pfaffian** | A fermion that is its own antiparticle. Integrating out a single Majorana field yields $\operatorname{Pf}(M)$ where $\operatorname{Pf}(M)^2 = \det(M)$. |
| **Plaquette** | The smallest $1 \times 1$ closed square of four links on the lattice; measures discrete gauge curvature $F_{\mu\nu}$. |
| **Reflection positivity** | The Euclidean path-integral condition that guarantees a physical quantum Hilbert space with positive-norm states. |
| **Saturated sector / Zero mode** | A topological gauge background (like an instanton) where the Dirac operator has exact zero eigenvalues ($D\lambda_0 = 0$). Bare Grassmann integrals vanish unless you insert enough gluino fields to "saturate" every zero mode. |
| **Supercurrent & Ward identity** | By Noether's theorem, SUSY has a conserved spin-$3/2$ current $S_\mu$. The **SUSY Ward identity** is its quantum version inside correlation functions—proving it holds as $a \to 0$ proves SUSY is restored. |
| **Twisted box / Center flux** | Modifying periodic boundary conditions on $T^4$ by an element of the center $\mathbb{Z}_2 = \{\pm \mathbf{1}\}$ of $SU(2)$ ('t Hooft flux). Useful for isolating fractional topological charge ($Q_{\text{top}} = 1/2$) and studying gluino bilinears cleanly. |

---

**Previous:** [← 3. Why Lattice SUSY Is Hard & How This Project Attacks It](03-why-lattice-susy-is-hard.md) · **Back to:** [Main README](../../README.md)
