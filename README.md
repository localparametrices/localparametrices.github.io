# Library of Local Parametrices

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25762708.svg)](https://doi.org/10.5281/zenodo.25762708)
[![Website](https://img.shields.io/badge/website-localparametrices.github.io-blue)](https://localparametrices.github.io/)

Static DLMF-style reference site for 19 local model Riemann–Hilbert problems (RHPs) used in Deift–Zhou steepest-descent analysis of orthogonal polynomials, random matrix ensembles, and integrable PDEs. All mathematical results belong to the original authors cited in each chapter; this repository standardizes notation, contour orientations, numerical checks, and Lean 4 formalizations in one place.

## At a Glance

| Component | Verified Scope |
|---|---|
| Reference catalog | 19 local model RHPs (6 regular, 13 transition; ranks $2\times 2$ through $(r+1)\times(r+1)$) |
| Formal verification | 91,775 LOC in `lean/LocalParametrices/` (184 library modules; 186 `.lean` files total), Lean 4.37.1 + Mathlib v4.37.1, 813 declarations checked in `lean/Certificate.lean`, 0 `sorry`s, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), with `lean/SHA256SUMS` and `lean/certificate.txt` |
| Formalization coverage | All 19 chapters formalized in Lean 4 (9 explicit models + 10 conditional Painlevé/tacnode models with 3 proved special existence cases), with explicit Previous Literature Equivalence maps across all 19 chapters in `LiteratureEquiv*.lean` |
| Symbolic & numerical checks | 9,647 LOC across 21 Python scripts in `checks/` (`mpmath` at 30 to 60 dps + `sympy`) verifying jumps, cyclic compatibility, Wronskians, Lax pairs, and asymptotics |
| Web architecture | Zero-dependency static HTML/CSS/JS with interactive SVG contours synced to jump tables, LaTeX copy/permalinks, *Previous Literature Equivalence* cards, and BibTeX (`bib/references.bib`) |
| Licensing & archival | Content: CC BY 4.0; Lean & Python code: Apache 2.0; Zenodo Concept DOI `10.5281/zenodo.25762708` |

## Quickstart

Requires Python 3.10+ with `mpmath` and `sympy` (plus optional `numpy` for `checks/check_24_painleve_iv_3x3.py`). With `uv` or a local Python environment:

```bash
python3 checks/verify_site_integrity.py --skip-py   # Fast static HTML, link, math, and metadata checks
uv run --with mpmath --with sympy python3 checks/check_01_airy.py   # Standalone check (Ch. 1)
uv run --with mpmath --with sympy --with numpy python3 checks/verify_site_integrity.py   # Full suite
```

To re-verify the full Lean 4 build from scratch (requires [Lean](https://lean-lang.org/install/)):

```bash
cd lean && lake exe cache get && lake build && lake env lean Certificate.lean
```

## Lean 4 Verification Scope

The `lean/` folder holds a standalone Lean 4.37.1 + Mathlib v4.37.1 project under the Apache License 2.0:

- **Full explicit-model proofs (9 chapters):** Chapters 1 (Airy), 2 (Bessel, real $\alpha > -1$), 3 (Birth-of-a-Cut Hermite), 4 (Confluent Hypergeometric), 5 (Gauss Hypergeometric), 6 (General Meijer-G, $\theta = 1/r$ including $r = 2$, real $\alpha > -1$), 8 (Hard-Edge Pearcey, direct 6-ray model for real $\alpha > -1$ and real $\tau$ with $\det\Phi_\alpha = \zeta^{-\alpha}$, exact 3-parameter left-gauge classification, and strict uniqueness under $\mathcal{O}(\zeta^{-1})$ or ODE; complex $\tau$ not yet covered), 16 (Parabolic Cylinder, constant-jump Miller $\mathbf{Q}$ and diagonal conjugation), and 17 (Pearcey) prove existence, uniqueness, and determinant directly.
- **Conditional Painlevé and tacnode proofs (10 chapters):** Chapters 7 (Hard-Edge Painlevé III), 9 (Hard-Edge Tacnode), 10 (Inhomogeneous Painlevé II), 11 (Painlevé I), 12 (Painlevé II), 13 (Painlevé IV), 14 (Painlevé V), 15 (Painlevé XXXIV), 18 (Tacnode), and 19 (3×3 Painlevé IV) prove uniqueness, determinant, Lax pair, and the Painlevé equation assuming an `Is...Family` holomorphic solution family with locally uniform expansions at infinity. Existence is proved in three special cases: Chapter 13 Painlevé IV parabolic cylinder (`pivPC_exists`), Chapter 14 Painlevé V one-point confluent hypergeometric (`pvConfluent_isSolution`) and trivial (`pvTrivial_isSolution`), and Chapter 15 Painlevé XXXIV $\alpha = 0$ Airy (`p34Airy_isSolution`).
- **Previous Literature Equivalences (all 19 chapters):** Explicit algebraic, orientation, branch-cut, local-behavior, ODE, and asymptotic equivalence maps to the primary papers across all 19 chapters are formalized in `lean/LocalParametrices/Model/LiteratureEquiv*.lean`.

## Contour Orientation Convention

Unbounded contour rays $\Sigma_k$ are oriented **outward from the singular point toward $\infty$** across 18 of the 19 chapters, with one explicit exception: Chapter 14 (Painlevé V) keeps the verbatim contour orientation of `[ClaeysKrasovsky2015, Fig. 1]` (where $\Gamma_3$ and $\Gamma_4$ point inward toward $-\ii$), and gives the exact transformation to the outward horizontal $[-1, 1]$ form in its *Previous Literature Equivalence* card.

- Walking outward along $\Sigma_k$, the $+$ side lies on the left (counterclockwise) and the $-$ side lies on the right (clockwise), with jump relation $\Psi_+(\zeta) = \Psi_-(\zeta) J_k$.
- On the negative real axis $\theta = \pi$ (oriented $0 \to -\infty$), the $+$ side is the lower half-plane ($\arg\zeta = -\pi^+$) and the $-$ side is the upper half-plane ($\arg\zeta = +\pi^-$).
- Finite segments state their direction explicitly in both text and diagrams.
- Reversing a classically inward ray swaps its $+$/$-$ banks and inverts its jump matrix: $J_{\mathrm{out}} = J_{\mathrm{cl}}^{-1}$. Reversed rays are marked in **bold red underlined text** (`.orient-diff`).

## Chapters (Canonical Order 1–19)

| Ch. | Directory | Rank | Class | Classical References |
|---|---|---|---|---|
| 1 | `chapters/01-airy/` | $2\times 2$ | Regular | `DKMVZ1999`, `Deift1999`, `BleherIts1999`, `dlmf` Ch. 9 |
| 2 | `chapters/02-bessel/` | $2\times 2$ | Regular | `KMVAV2004`, `Vanlessen2007`, `dlmf` Ch. 10 |
| 3 | `chapters/19-birth-of-a-cut-hermite/` | $2\times 2$ | Transition | `Claeys2008`, `Mo2008`, `BertolaLee2009`, `Deift1999`, `dlmf` |
| 4 | `chapters/04-confluent-hypergeometric/` | $2\times 2$ | Regular | `ItsKrasovsky2008`, `DIK2011`, `FMS2011`, `dlmf` Ch. 13 |
| 5 | `chapters/21-gauss-hypergeometric/` | $2\times 2$ | Regular | `Jimbo1982`, `ItsLisovyyProkhorov2018`, `GavrylenkoLisovyy2018`, `DIK2011`, `JMU1981`, `JimboMiwa1981`, `FIKN2006`, `dlmf` |
| 6 | `chapters/16-general-meijer-g/` | $(r+1)\times(r+1)$ | Regular | `Molag2021`, `KuijlaarsMolag2019`, `KuijlaarsZhang2014`, `dlmf` Ch. 16 |
| 7 | `chapters/18-hard-edge-painleve-iii/` | $2\times 2$ | Transition | `XuDaiZhao2014`, `XuDaiZhao2015`, `BrightmoreMezzadriMo2015`, `dlmf` |
| 8 | `chapters/22-hard-edge-pearcey/` | $3\times 3$ | Transition | `KMFW2011`, `KMFW2009`, `dlmf` |
| 9 | `chapters/23-hard-edge-tacnode/` | $4\times 4$ | Transition | `Delvaux2013`, `DelvauxGeudensZhang2013`, `DKZ2011`, `FIKN2006`, `dlmf` |
| 10 | `chapters/20-inhomogeneous-painleve-ii/` | $2\times 2$ | Transition | `IKO2008`, `ClaeysKuijlaarsVanlessen2008`, `ClaeysKuijlaars2008`, `FIKN2006`, `dlmf` |
| 11 | `chapters/11-painleve-i/` | $2\times 2$ | Transition | `BertolaTovbis2013`, `DubrovinGK2009`, `Kapaev2004`, `DuitsKuijlaars2006`, `CostinHuangTanveer2014`, `FIKN2006`, `dlmf` Ch. 32 |
| 12 | `chapters/05-painleve-ii/` | $2\times 2$ | Transition | `FlaschkaNewell1980`, `HastingsMcLeod1980`, `BleherIts2003`, `ClaeysKuijlaars2006`, `FIKN2006`, `dlmf` Ch. 32 |
| 13 | `chapters/13-painleve-iv/` | $2\times 2$ | Transition | `JimboMiwa1981`, `KapaevHubert1999`, `DaiKuijlaars2009`, `FIKN2006`, `Miller2018`, `dlmf` Ch. 32 |
| 14 | `chapters/06-painleve-v/` | $2\times 2$ | Transition | `JMMS1980`, `JMU1981`, `JimboMiwa1981`, `CIK2011`, `ClaeysKrasovsky2015`, `FIKN2006`, `dlmf` Ch. 32 |
| 15 | `chapters/07-painleve-xxxiv/` | $2\times 2$ | Transition | `IKO2008`, `IKO2009`, `FIKN2006`, `dlmf` Ch. 32 & 9 |
| 16 | `chapters/03-parabolic-cylinder/` | $2\times 2$ | Regular | `Its1981`, `DeiftZhou1993`, `Miller2018`, `DiengMcLaughlinMiller2019`, `BorgheseJenkinsMcLaughlin2018`, `dlmf` Ch. 12 & 5 |
| 17 | `chapters/15-pearcey/` | $3\times 3$ | Transition | `BleherKuijlaars2007`, `BertolaCafasso2012`, `GeudensZhang2015`, `dlmf` |
| 18 | `chapters/17-tacnode/` | $4\times 4$ | Transition | `DKZ2011`, `DuitsGeudens2013`, `Delvaux2018`, `Kuijlaars2014`, `HastingsMcLeod1980`, `FIKN2006`, `dlmf` |
| 19 | `chapters/24-painleve-iv-3x3/` | $3\times 3$ | Transition | `WangZhu2025`, `DeiftZhou1993`, `FIKN2006`, `dlmf` |

**Regular** models describe a point of a fixed, generic type (inside the spectrum, at an ordinary edge, at a jump, or at a single saddle). **Transition** models describe the passage between two such situations.

## Uses, Guides, and Contributing New Models

- `models.html` (Uses and Guides) lists the problems in which each model appears, practical normalization and matching guidance, and all cited references by chapter.
- All 19 chapters above, including the higher-rank **General Meijer-G** (Ch. 6), **Hard-Edge Pearcey** (Ch. 8), **Hard-Edge Tacnode** (Ch. 9), **Pearcey** (Ch. 17), **Tacnode** (Ch. 18), and **3×3 Painlevé IV** (Ch. 19) models, ship with HTML reference pages, Python verification scripts, and Lean 4 formalizations.

To contribute a *new* local parametrix beyond these 19 chapters, follow the same structure:

1. Orient every unbounded contour ray **outward from the singular point toward $\infty$**, and mark any reversal relative to the cited reference in bold red underline (`.orient-diff`).
2. Supply `chapters/<NN>-<slug>/index.html` using `assets/style.css` and `assets/site.js`, including an explicit *Previous Literature Equivalence* card.
3. Add a standalone Python check script `checks/check_<NN>_<slug>.py` verifying jumps, determinant, ODE/Lax pair, and asymptotics with `sympy` and high-precision `mpmath` (`mp.mp.dps`).
4. Add BibTeX entries to `bib/references.bib` (Lean files belong in `lean/`) and register the chapter in `checks/verify_site_integrity.py`.

## Architecture and Repository Layout

```text
parametrices-preview/
  index.html                  Landing catalog with search, filters, decision table, mini SVG contours
  models.html                 Uses and Guides: applications, normalization/matching guide, references
  genesis.html                Project scope, editorial conventions, and verification workflow
  cite.html                   DLMF-style citation guide and BibTeX snippets
  README.md                   This file
  assets/
    style.css                 Editorial DLMF-style stylesheet (light/dark via color-scheme + light-dark())
    site.js                   Theme toggle, equation copy/permalink, SVG-to-table sync, search, ToC scroll-spy
  lean/                       Standalone Lean 4.37.1 + Mathlib project, HTML source pages, certificate output
  bib/
    references.bib            Master BibTeX bibliography
    index.html                Formatted BibTeX browser page
  chapters/
    01-airy/                  index.html
    ...
    23-hard-edge-tacnode/     index.html
    24-painleve-iv-3x3/       index.html
  checks/
    check_01_airy.py ... check_24_painleve_iv_3x3.py
    verify_site_integrity.py  Master gate checking scripts, HTML links, math balance, and metadata
```

## Verification

Requirements: Python 3.10+ with `mpmath` and `sympy` (and optionally `numpy`, for the numerical part of `check_24_painleve_iv_3x3.py`). Every script configures precision with `mp.mp.dps` (not `mp.dps`).

Run fast static HTML, link, math-delimiter, and metadata checks without executing Python numerical scripts:

```bash
python3 checks/verify_site_integrity.py --skip-py
```

Run the full integrity check including all standalone symbolic and numerical scripts:

```bash
python3 checks/verify_site_integrity.py
```

Run an individual chapter check:

```bash
python3 checks/check_01_airy.py
```

## Lean Code: Where It Is and How to Verify It

Everything is in `lean/`, a complete Lean project (Lean 4.37.1, Mathlib v4.37.1) that works independently of the rest of this repository:

| File | Content |
|---|---|
| `lean/LocalParametrices/` | The Lean source: `Model/` has the model problems chapter by chapter, `RiemannHilbert/` the general theorems, `SpecialFunctions/` the special functions |
| `lean/README.md` | Which theorem belongs to which chapter, what is assumed, and what is not covered ("Differences from the text") |
| `lean/Certificate.lean`, `lean/certificate.txt` | The list of main theorems, and the axioms that Lean reports for each |
| `lean/SHA256SUMS` | SHA-256 hashes of the checked source files |
| `lean/LocalParametrices-lean.zip` | The same project in one archive |
| `chapters/<NN>-<slug>/index.html#lean` | Each chapter's statements next to the Lean definitions and theorems |

There are two separate things to verify:

1. **The proofs are correct.** Lean checks this. With [Lean](https://lean-lang.org/install/) installed, run in `lean/`:

   ```bash
   lake exe cache get              # downloads compiled Mathlib, several GB
   lake build                      # Lean checks every proof
   lake env lean Certificate.lean  # prints the contents of certificate.txt
   ```

   The build must finish without errors, and the last command must list only the axioms `propext`, `Classical.choice`, and `Quot.sound`. An unfinished proof would show `sorryAx`.

2. **The Lean statements say what the chapters say.** Lean cannot check this, so it needs human review. For each chapter, compare the contour, jump matrices, normalization at infinity, and condition at the origin in `chapters/<NN>-<slug>/index.html` with the definitions in `lean/LocalParametrices/Model/`, then read the hypotheses of the main theorems. For the Painlevé and tacnode chapters, check in particular that the existence of a solution family is a hypothesis (outside the three proved special cases listed above).

## Hosting on GitHub Pages

All pages are static HTML/CSS/JS with relative local links and no `fetch()` calls, so they open directly via `file://` and deploy directly on GitHub Pages (with KaTeX `0.16.11` loaded from jsDelivr CDN):

1. Push the repository contents to the root (or `docs/`) of a GitHub repository.
2. In **Settings -> Pages**, set the source branch and folder (`/` or `/docs`).
3. GitHub Pages serves `index.html` and every `chapters/XX-*/index.html` with zero build step.
