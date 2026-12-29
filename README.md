# Library of Local Parametrices

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25762708.svg)](https://doi.org/10.5281/zenodo.25762708)
[![Website](https://img.shields.io/badge/website-localparametrices.github.io-blue)](https://localparametrices.github.io/)

Static DLMF-style reference site and companion `amsart` LaTeX monographs for twenty-one local model Riemann–Hilbert problems (RHPs) used in steepest-descent analysis of orthogonal polynomials, random matrix ensembles, and integrable PDEs.

> **Scope note:** This repository contains HTML reference pages, verified LaTeX sources and PDFs, shared styles/macros, BibTeX metadata, and Python (`mpmath` + `sympy`) verification scripts. The `lean/` folder holds the Lean 4 verification of the main theorems of chapters 01 (Airy), 02 (Bessel), 03 (parabolic cylinder, real and complex-parameter forms), 04 (confluent hypergeometric), 05 (Painlevé II), 06 (Painlevé V), 07 (Painlevé XXXIV), 08 (Meijer-G), 11 (Painlevé I), 13 (Painlevé IV), 14 (discrete Gamma), 15 (Pearcey), 16 (general Meijer-G), 17 (tacnode), 18 (hard-edge Painlevé III), 19 (Hermite), 20 (inhomogeneous Painlevé II), 21 (Gauss hypergeometric), 22 (hard-edge Pearcey), 23 (hard-edge tacnode) and 24 (3×3 Painlevé IV), and of the exact arrows of the degeneration scheme, under the Apache License 2.0. For chapters 05, 06, 07, 11, 13, 17, 18, 20, 23 and 24 a holomorphic solution family with locally uniform expansions is assumed, except for the parabolic cylinder case of chapter 13, where existence is proved.

## Universal Outward-Ray Convention

Every unbounded contour ray $\Sigma_k$ is oriented **outward from the singular point toward $\infty$**:

- Walking outward along $\Sigma_k$, the $+$ side lies on the left (counterclockwise) and the $-$ side lies on the right (clockwise), with jump relation $\Psi_+(\zeta) = \Psi_-(\zeta) J_k$.
- On the negative real axis $\theta = \pi$ (oriented $0 \to -\infty$), the $+$ side is the lower half-plane ($\arg\zeta = -\pi^+$) and the $-$ side is the upper half-plane ($\arg\zeta = +\pi^-$).
- Finite segments (such as the interval between two singular points in Painlevé V) have their direction stated explicitly in both text and diagrams.
- Reversing a classically inward ray swaps its $+$/$-$ banks and inverts its jump matrix: $J_{\mathrm{out}} = J_{\mathrm{cl}}^{-1}$. Wherever our outward orientation differs from the cited classical reference, it is highlighted in **bold red underlined text** (`.orient-diff` in HTML, `\orientdiff{...}` in LaTeX) with a one-line explanation.

## Chapters

| Ch. | Directory | Rank | Class | Classical References |
|---|---|---|---|---|
| 1 | `chapters/01-airy/` | $2\times 2$ | Regular | `DKMVZ1999`, `Deift1999`, `BleherIts1999`, `dlmf` Ch. 9 |
| 2 | `chapters/02-bessel/` | $2\times 2$ | Regular | `KMVAV2004`, `Vanlessen2007`, `dlmf` Ch. 10 |
| 3 | `chapters/03-parabolic-cylinder/` | $2\times 2$ | Regular | `Its1981`, `DeiftZhou1993`, `Miller2018`, `BilmanLM2020`, `BilmanM2025`, `dlmf` Ch. 12 & 5 |
| 4 | `chapters/04-confluent-hypergeometric/` | $2\times 2$ | Regular | `ItsKrasovsky2008`, `DIK2011`, `FMS2011`, `dlmf` Ch. 13 |
| 5 | `chapters/05-painleve-ii/` | $2\times 2$ | Transition | `FlaschkaNewell1980`, `HastingsMcLeod1980`, `BleherIts2003`, `ClaeysKuijlaars2006`, `FIKN2006`, `dlmf` Ch. 32 |
| 6 | `chapters/06-painleve-v/` | $2\times 2$ | Transition | `JMMS1980`, `JMU1981`, `JimboMiwa1981`, `CIK2011`, `ClaeysKrasovsky2015`, `FIKN2006`, `dlmf` Ch. 32 |
| 7 | `chapters/07-painleve-xxxiv/` | $2\times 2$ | Transition | `IKO2008`, `IKO2009`, `FIKN2006`, `dlmf` Ch. 32 & 9 |
| 8 | `chapters/08-meijer-g/` | $3\times 3$ | Regular | `KuijlaarsMolag2019`, `Luke1969`, `dlmf` Ch. 16 |
| 11 | `chapters/11-painleve-i/` | $2\times 2$ | Transition | `BertolaTovbis2013`, `DubrovinGK2009`, `Kapaev2004`, `DuitsKuijlaars2006`, `CostinHuangTanveer2014`, `ClaeysVanlessen2007`, `ClaeysVanlessen2007NL`, `ClaeysGrava2009`, `FIKN2006`, `dlmf` Ch. 32 |
| 13 | `chapters/13-painleve-iv/` | $2\times 2$ | Transition | `JimboMiwa1981`, `KapaevHubert1999`, `DaiKuijlaars2009`, `FIKN2006`, `Miller2018`, `dlmf` Ch. 32 |
| 14 | `chapters/14-discrete-gamma-bkmm/` | $2\times 2$ | Regular | `BKMM2007`, `Liechty2012`, `dlmf` Ch. 5 |
| 15 | `chapters/15-pearcey/` | $3\times 3$ | Transition | `BrezinHikami1998`, `BleherKuijlaars2004`, `BleherKuijlaars2007`, `TracyWidom2006`, `BertolaCafasso2012`, `dlmf` |
| 16 | `chapters/16-general-meijer-g/` | $(r+1)\times(r+1)$ | Regular | `KuijlaarsZhang2014`, `KuijlaarsMolag2019`, `Molag2021`, `Luke1969`, `dlmf` |
| 17 | `chapters/17-tacnode/` | $4\times 4$ | Transition | `DKZ2011`, `DuitsGeudens2013`, `Delvaux2018`, `Kuijlaars2014`, `HastingsMcLeod1980`, `FIKN2006`, `dlmf` |
| 18 | `chapters/18-hard-edge-painleve-iii/` | $2\times 2$ | Transition | `XuDaiZhao2014`, `XuDaiZhao2015`, `BrightmoreMezzadriMo2015`, `dlmf` |
| 19 | `chapters/19-birth-of-a-cut-hermite/` | $2\times 2$ | Transition | `Claeys2008`, `Mo2008`, `BertolaLee2009`, `BertolaLee2010`, `Deift1999`, `dlmf` |
| 20 | `chapters/20-inhomogeneous-painleve-ii/` | $2\times 2$ | Transition | `ClaeysKuijlaarsVanlessen2008`, `ClaeysKuijlaars2008`, `FIKN2006`, `dlmf` |
| 21 | `chapters/21-gauss-hypergeometric/` | $2\times 2$ | Regular | `Jimbo1982`, `ItsLisovyyProkhorov2018`, `GavrylenkoLisovyy2018`, `DIK2011`, `JMU1981`, `JimboMiwa1981`, `FIKN2006`, `dlmf` |
| 22 | `chapters/22-hard-edge-pearcey/` | $3\times 3$ | Transition | `KMFW2011`, `DesrosiersForrester2008`, `DelvauxVeto2015`, `dlmf` |
| 23 | `chapters/23-hard-edge-tacnode/` | $4\times 4$ | Transition | `DKRZ2012`, `Delvaux2013`, `DelvauxGeudensZhang2013`, `DelvauxVeto2015`, `DKZ2011`, `FIKN2006`, `dlmf` |
| 24 | `chapters/24-painleve-iv-3x3/` | $3\times 3$ | Transition | `WangZhu2025` (preprint), `CharlierLenellsWang2023`, `DeiftZhou1993`, `FIKN2006`, `dlmf` |

**Regular** models describe a point of a fixed, generic type (inside the spectrum, at an ordinary edge, at a jump or at a single saddle). **Transition** models describe the passage between two such situations.

## Degeneration Scheme and List of Uses

- `degenerations.html` draws how the models reduce to one another. Each chapter has a section "Degenerations" with its own part of the scheme. Both read the JSON object at the top of `assets/degenerations.js`; to add an arrow, add an entry there, then repeat it in the `.tex` file of the two chapters. `checks/check_degenerations.py` tests the exact arrows that no chapter script covers.
- `models.html` (Uses and Guides) lists, for each model, the problems in which it is used, and all references with the chapters that cite them.

## Completed Higher-Rank Models & Contributing New Models

All twenty-one chapters listed above—including the higher-rank **Pearcey** (Ch. 15), **General Meijer-G** (Ch. 16), **Tacnode** (Ch. 17), **Hard-Edge Pearcey** (Ch. 22), and **Hard-Edge Tacnode** (Ch. 23) models—are now complete with HTML reference pages, compiled TeX/PDF monographs, Python verification scripts, and Lean 4 formalizations. (Ch. 24 is displayed as Chapter 21.)

If you would like to contribute a *new* local parametrix beyond these 21 chapters, follow the same structure:

1. Orient every unbounded contour ray **outward from the singular point toward $\infty$**, and mark any reversal relative to the cited reference in bold red underline (`.orient-diff` / `\orientdiff{...}`, wrapping math and `\cite` inside `\mbox{...}`).
2. Supply `chapters/<NN>-<slug>/<slug>_parametrix.tex` (using `tex_shared/macros.tex`), a compiled PDF with zero LaTeX/BibTeX errors, and a matching `chapters/<NN>-<slug>/index.html` using `assets/style.css` and `assets/site.js`.
3. Add a standalone Python check script `checks/check_<NN>_<slug>.py` verifying jumps, determinant, ODE/Lax pair, and asymptotics with `sympy` and high-precision `mpmath` (`mp.mp.dps`).
4. Add BibTeX entries to `bib/references.bib` (Lean files belong in `lean/`) and register the chapter in `checks/verify_site_integrity.py`.

## Layout

```text
Library-local-problems/
  index.html                  Landing catalog with search, filters, decision matrix, mini SVG contours
  degenerations.html          Degeneration scheme: clickable map and table of all arrows
  models.html                 Where each model is used; all references with the chapters that cite them
  README.md                   This file
  assets/
    style.css                 Editorial DLMF-style stylesheet (light/dark via color-scheme + light-dark())
    site.js                   Theme toggle, equation copy/permalink, SVG-to-table sync, search, ToC scroll-spy
    degenerations.js / .css   Data and drawing of the degeneration scheme
  lean/                       Lean 4 project for chapters 01, 02, 03, 04, 05, 06, 07, 08, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23 and 24, source pages, certificate output
  bib/
    references.bib            Shared BibTeX bibliography
  tex_shared/
    macros.tex                Shared packages, \orientdiff, math macros, and TikZ styles
  chapters/
    01-airy/                  index.html, airy_parametrix.tex, airy_parametrix.pdf
    ...
    14-discrete-gamma-bkmm/   index.html, discrete_gamma_parametrix.tex, discrete_gamma_parametrix.pdf
    ...
    23-hard-edge-tacnode/     index.html, hard_edge_tacnode_parametrix.tex, hard_edge_tacnode_parametrix.pdf
    24-painleve-iv-3x3/       index.html, painleve_iv_3x3_parametrix.tex, painleve_iv_3x3_parametrix.pdf
  checks/
    check_01_airy.py ... check_24_painleve_iv_3x3.py
    check_degenerations.py    Exact arrows of the degeneration scheme
    verify_site_integrity.py  Master gate checking scripts, PDFs/logs, HTML links, and orientation parity
```

## Verification

Requirements: Python 3.10+ with `mpmath` and `sympy` (and optionally `numpy`, for the numerical part of `check_24_painleve_iv_3x3.py`), and TeX Live (`pdflatex`, `bibtex`). Note that every script configures precision with `mp.mp.dps` (not `mp.dps`).

Run the master integrity check:

```bash
python checks/verify_site_integrity.py
```

Run an individual chapter check:

```bash
python checks/check_01_airy.py
```

## Lean Code: Where It Is and How to Verify It

Everything is in `lean/`, a complete Lean project (Lean 4.37.1, Mathlib v4.37.1) that works without the rest of this folder:

| File | Content |
|---|---|
| `lean/LocalParametrices/` | The Lean source: `Model/` has the model problems chapter by chapter, `RiemannHilbert/` the general theorems, `SpecialFunctions/` the functions |
| `lean/README.md` | Which theorem belongs to which chapter, what is assumed, and what is not covered ("Differences from the text") |
| `lean/Certificate.lean`, `lean/certificate.txt` | The list of main theorems, and the axioms that Lean reports for each |
| `lean/LocalParametrices-lean.zip` | The same project in one file, to send or upload |
| `chapters/<NN>-<slug>/index.html#lean` | Each chapter's statements next to the Lean definitions and theorems |

There are two separate things to verify.

1. **The proofs are correct.** Lean checks this. With [Lean](https://lean-lang.org/install/) installed, run in `lean/`:

   ```bash
   lake exe cache get              # downloads compiled Mathlib, several GB
   lake build                      # Lean checks every proof
   lake env lean Certificate.lean  # should print the contents of certificate.txt
   ```

   The build must finish without errors, and the last command must list only the axioms `propext`, `Classical.choice` and `Quot.sound`. An unfinished proof would show `sorryAx`.

2. **The Lean statements say what the chapters say.** Lean cannot check this, so it needs a reader, or another AI. For each chapter, compare the contour, the jump matrices, the normalization at infinity and the condition at the origin in the `.tex` file with the definitions in `lean/LocalParametrices/Model/`, then read the hypotheses of the main theorems. An AI needs `lean/LocalParametrices-lean.zip` and the chapter's `.tex` file. For the Painlevé and tacnode chapters, check in particular that the existence of a solution is a hypothesis.

## Rebuilding LaTeX PDFs

From inside any chapter directory (e.g., `chapters/01-airy/`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error airy_parametrix.tex
bibtex airy_parametrix
pdflatex -interaction=nonstopmode -halt-on-error airy_parametrix.tex
pdflatex -interaction=nonstopmode -halt-on-error airy_parametrix.tex
```

## Hosting on GitHub Pages

All pages are static HTML/CSS/JS with relative local links and no `fetch()` calls, so they open directly via `file://` and deploy directly on GitHub Pages (with KaTeX `0.16.11` loaded from jsDelivr CDN):

1. Push the contents of `Library-local-problems/` to the root (or `docs/`) of a GitHub repository.
2. In **Settings → Pages**, set the source branch and folder (`/` or `/docs`).
3. GitHub Pages serves `index.html` and every `chapters/XX-*/index.html` with zero build step.
