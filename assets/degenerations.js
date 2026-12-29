/* Degeneration scheme: data and drawing.
 *
 * The object below is plain JSON. To add an arrow, add an entry to "edges":
 *   n      number (shown on the map)        from, to   ids of nodes
 *   type   one of "types"                   short      a few words for the label
 *   ev     one of "evidence"                text       the statement (KaTeX between $...$)
 *   refs   keys of bib/references.bib       via        points on the way, for the map
 *   lean   file in lean/LocalParametrices/Model, declaration, what is not covered
 * Models without arrows have no x, y and are not on the map.
 * Both the full map (degenerations.html) and the section of each chapter read it.
 * checks/verify_site_integrity.py tests ids, links and references. */
window.LLP_DEGENERATIONS = {
 "size": [
  1044,
  886
 ],
 "types": {
  "parameter": "Special value of a parameter",
  "fold": "Change of variable ζ ↦ ζ²",
  "limit": "Scaling limit, same matrix size",
  "rank": "Scaling limit, smaller matrices"
 },
 "evidence": {
  "exact": "Exact identity",
  "paper": "Limit from the literature"
 },
 "nodes": {
  "airy": {"name": "Airy", "sub": "soft edge · Ai", "chapter": 1, "kind": "regular", "href": "chapters/01-airy/index.html", "x": 605, "y": 850},
  "bessel": {"name": "Bessel", "sub": "hard edge · I, K", "chapter": 2, "kind": "regular", "href": "chapters/02-bessel/index.html", "x": 452, "y": 714},
  "hermite": {"name": "Birth-of-a-Cut Hermite", "sub": "new cut · Hₖ", "chapter": 3, "kind": "transition", "href": "chapters/19-birth-of-a-cut-hermite/index.html", "note": "No degeneration to another model of this library is recorded here."},
  "chg": {"name": "Confluent Hypergeometric", "sub": "root and jump · ₁F₁", "chapter": 4, "kind": "regular", "href": "chapters/04-confluent-hypergeometric/index.html", "x": 434, "y": 442},
  "gamma": {"name": "Discrete Gamma", "sub": "saturated edge · Γ", "chapter": 5, "kind": "regular", "href": "chapters/14-discrete-gamma-bkmm/index.html", "note": "No degeneration to another model of this library is recorded here. In [BKMM2007] this model is used next to Airy and Painlevé II ones, which appear at other points of the same problem and are not limits of it."},
  "gauss": {"name": "Gauss Hypergeometric", "sub": "three points · ₂F₁", "chapter": 6, "kind": "regular", "href": "chapters/21-gauss-hypergeometric/index.html", "note": "No degeneration to another model of this library is recorded here."},
  "gmg": {"name": "General Meijer-G", "sub": "hard edge, θ = 1/r", "chapter": 7, "kind": "regular", "href": "chapters/16-general-meijer-g/index.html", "x": 218, "y": 306},
  "p3": {"name": "Hard-Edge Painlevé III", "sub": "essential singularity", "chapter": 8, "kind": "transition", "href": "chapters/18-hard-edge-painleve-iii/index.html", "x": 635, "y": 578},
  "hep": {"name": "Hard-Edge Pearcey", "sub": "cusp at a wall", "chapter": 9, "kind": "transition", "href": "chapters/22-hard-edge-pearcey/index.html", "x": 198, "y": 170},
  "het": {"name": "Hard-Edge Tacnode", "sub": "touching a wall", "chapter": 10, "kind": "transition", "href": "chapters/23-hard-edge-tacnode/index.html", "x": 790, "y": 34, "note": "The hard-edge Pearcey process is treated in [DelvauxVeto2015] next to the hard-edge tacnode process, as a separate scaling. No theorem connecting the two is known to us, so no arrow is drawn."},
  "ip2": {"name": "Inhomogeneous Painlevé II", "sub": "root at a closing gap", "chapter": 11, "kind": "transition", "href": "chapters/20-inhomogeneous-painleve-ii/index.html", "x": 687, "y": 306},
  "mg": {"name": "Meijer-G", "sub": "hard edge, θ = 1/2", "chapter": 12, "kind": "regular", "href": "chapters/08-meijer-g/index.html", "x": 206, "y": 578},
  "p1": {"name": "Painlevé I", "sub": "gradient catastrophe", "chapter": 13, "kind": "transition", "href": "chapters/11-painleve-i/index.html", "x": 132, "y": 442},
  "p2": {"name": "Painlevé II", "sub": "closing gap", "chapter": 14, "kind": "transition", "href": "chapters/05-painleve-ii/index.html", "x": 800, "y": 442},
  "p4": {"name": "Painlevé IV", "sub": "saddle meets endpoint", "chapter": 15, "kind": "transition", "href": "chapters/13-painleve-iv/index.html", "x": 729, "y": 170},
  "p5": {"name": "Painlevé V", "sub": "merging singularities", "chapter": 16, "kind": "transition", "href": "chapters/06-painleve-v/index.html", "x": 446, "y": 34},
  "p34": {"name": "Painlevé XXXIV", "sub": "root at a soft edge", "chapter": 17, "kind": "transition", "href": "chapters/07-painleve-xxxiv/index.html", "x": 617, "y": 442},
  "pc": {"name": "Parabolic Cylinder", "sub": "saddle point · D", "chapter": 18, "kind": "regular", "href": "chapters/03-parabolic-cylinder/index.html", "x": 839, "y": 578},
  "pearcey": {"name": "Pearcey", "sub": "interior cusp", "chapter": 19, "kind": "transition", "href": "chapters/15-pearcey/index.html", "x": 891, "y": 306},
  "tac": {"name": "Tacnode", "sub": "touching soft edges", "chapter": 20, "kind": "transition", "href": "chapters/17-tacnode/index.html", "x": 912, "y": 170},
  "p43": {"name": "3×3 Painlevé IV", "sub": "three saddles merge", "chapter": 21, "kind": "transition", "href": "chapters/24-painleve-iv-3x3/index.html", "note": "No degeneration to another model of this library is recorded here."},
  "bo": {"name": "Bessel origin", "sub": "root in the bulk · J", "chapter": 4, "kind": "special", "href": "chapters/04-confluent-hypergeometric/index.html#bessel-origin", "x": 452, "y": 578}
 },
 "edges": [
  {"n": 1, "from": "gmg", "to": "mg", "type": "parameter", "short": "r = 2", "ev": "exact", "text": "Take $r = 2$, canonical ray angle $\\varphi = \\frac{2\\pi}{3}$, $\\alpha \\in \\mathbb{R}$ with $\\alpha > -1$, and $\\vec\\nu = (\\alpha, 0, \\frac{1}{2})$. The two model problems coincide up to the constant factor $\\diag(1,-1,-1)$ on the left.", "refs": ["KuijlaarsZhang2014", "KuijlaarsMolag2019"], "via": [[234, 442]], "lean": ["HardEdgeMeijer", "mgPsi_eq", "canonical angle φ = 2π/3 and real α > -1"]},
  {"n": 2, "from": "gmg", "to": "bessel", "type": "parameter", "short": "r = 1", "ev": "exact", "text": "Extending the General Meijer-$G$ formulas to $r = 1$ with $\\vec\\nu = (\\alpha, 0)$ and ray angle $\\varphi = \\frac{\\pi}{3}$, the reflected solution $\\Psi_{\\mathrm{gmg}}(\\zeta)$ coincides with the hard-edge Bessel parametrix $\\Psi_{\\mathrm{Be}}(-\\zeta; \\alpha)$ up to a constant matrix on the left and distinct constant matrices on the right in $\\mathbb{C}^+$ and $\\mathbb{C}^-$. On $z > 0$, $G_{0,2}^{1,0}(\\alpha; 0 \\mid z) = z^{\\alpha/2} J_\\alpha(2\\sqrt{z})$, and $I_\\alpha, K_\\alpha$ appear after $\\zeta \\mapsto -\\zeta$. For the kernels in [KuijlaarsZhang2014, §5.3], $K_\\alpha(x,y) = 4(y/x)^{\\alpha/2} K^{\\mathrm{Be}}_\\alpha(4x,4y)$.", "refs": ["KuijlaarsZhang2014"], "via": [[283, 442], [312, 578]], "lean": ["DegenerationMeijerBessel", "meijerPsi_eq_besselPsi_upper", "matrix identity at -ζ (see also meijerPsi_eq_besselPsi_lower for C⁻); kernel scaling is cited"]},
  {"n": 3, "from": "p5", "to": "chg", "type": "parameter", "short": "α₂ = β₂ = 0", "ev": "exact", "text": "If one of the two singular points is trivial ($\\alpha_2 = \\beta_2 = 0$), with $\\Re\\alpha_1 > -\\frac{1}{2}$ and non-resonant $\\alpha_1 \\pm \\beta_1 \\notin \\mathbb{Z}_{\\le -1}$, then for every $s > 0$ the solution of $\\mathrm{P}_{\\mathrm{V}}$ off its contour is the confluent hypergeometric parametrix with parameters $(\\alpha_1, \\beta_1)$, evaluated at $s(\\zeta+1)$, up to a constant matrix on the left and a regionwise constant matrix on the right.", "refs": ["ClaeysKrasovsky2015"], "via": [[446, 170], [446, 306]], "lean": ["DegenerationPVConfluent", "pv_eq_chPsi", "for formal pvRHP with O(ζ⁻¹) normalization and admissible CHParam α₁ β₁ (see also pvConfluent_isSolution)"]},
  {"n": 4, "from": "p5", "to": "chg", "type": "limit", "short": "s → 0⁺", "ev": "paper", "text": "As $s \\to 0^+$ with $\\Re(\\alpha_1 + \\alpha_2) > -\\frac{1}{2}$ (and non-resonant $(\\alpha_1+\\alpha_2) \\pm (\\beta_1+\\beta_2) \\notin \\mathbb{Z}_{\\le -1}$), in the rescaled variable $\\xi = s\\zeta$ the two singular points merge into one confluent hypergeometric parametrix with parameters $\\alpha_1 + \\alpha_2$ and $\\beta_1 + \\beta_2$. (When $-1 < \\Re(\\alpha_1 + \\alpha_2) < -\\frac{1}{2}$, a $\\sigma_3$-conjugation shifts the limiting root exponent to $\\alpha_1 + \\alpha_2 + 1$.)", "refs": ["ClaeysKrasovsky2015"], "via": [[446, 170], [446, 306]]},
  {"n": 5, "from": "chg", "to": "bo", "type": "parameter", "short": "β = 0", "ev": "exact", "text": "Without the jump ($\\beta = 0$, $\\Re\\alpha > -\\frac{1}{2}$) the Kummer functions reduce to modified Bessel functions $I_{\\alpha \\pm 1/2}$ and $K_{\\alpha \\pm 1/2}$ of argument $\\pm\\frac{\\ii\\zeta}{2}$. This is the model for a pure root $|x|^{2\\alpha}$ inside the bulk.", "refs": ["KuijlaarsVanlessen2003", "DIK2011"], "via": [], "lean": ["DegenerationConfluentBessel", "chPsi_zero_eq_right", "right half-plane (see also chPsi_zero_eq_left for the left half-plane)"]},
  {"n": 6, "from": "bo", "to": "bessel", "type": "fold", "short": "ζ ↦ ζ²", "ev": "exact", "text": "Let $K^{\\mathrm{o}}_\\alpha(x,y) = \\frac{\\sqrt{xy}}{2}\\frac{J_{\\alpha+1/2}(x)J_{\\alpha-1/2}(y) - J_{\\alpha-1/2}(x)J_{\\alpha+1/2}(y)}{x - y}$ be the bulk Bessel kernel at the origin (in [KuijlaarsVanlessen2003, (1.4)], $\\pi K^{\\mathrm{o}}_\\alpha(\\pi u, \\pi v)$) and $K^{\\mathrm{Be}}_\\nu(u,v) = \\frac{\\sqrt{v}\\,J_\\nu(\\sqrt{u})J'_\\nu(\\sqrt{v}) - \\sqrt{u}\\,J'_\\nu(\\sqrt{u})J_\\nu(\\sqrt{v})}{2(u - v)}$ the hard-edge Bessel kernel. For $x, y > 0$ with $x \\neq y$ (and by continuous extension on $x = y$), $K^{\\mathrm{o}}_\\alpha(x,y) \\pm K^{\\mathrm{o}}_\\alpha(x,-y) = 2\\sqrt{xy}\\,K^{\\mathrm{Be}}_{\\alpha\\mp 1/2}(x^2,y^2)$. The even and odd parts each give one hard edge.", "refs": ["KuijlaarsVanlessen2003"], "via": [], "lean": ["DegenerationBesselFold", "besselOriginKernel_add", "for x, y > 0, x ≠ y (see also besselOriginKernel_sub for the odd sign)"]},
  {"n": 7, "from": "bessel", "to": "airy", "type": "limit", "short": "α → ∞", "ev": "paper", "text": "For large order $\\alpha \\to +\\infty$ the hard edge turns into a soft edge: near the turning point $x = \\alpha^2$, $J_\\alpha$ is approximated by $\\operatorname{Ai}$ and the rescaled Bessel kernel converges to the Airy kernel.", "refs": ["BorodinForrester2003", "dlmf"], "via": []},
  {"n": 8, "from": "ip2", "to": "p2", "type": "parameter", "short": "α = 0", "ev": "exact", "text": "For $\\alpha = 0$ (with $s_1 + s_2 + s_3 + s_1 s_2 s_3 = 0$) the singularity at $\\zeta = 0$ disappears and the model problem is equivalent to homogeneous Painlevé II.", "refs": ["ClaeysKuijlaarsVanlessen2008", "FIKN2006"], "via": [], "lean": ["PainleveIIHomogeneous", "piiHom_isSolution_iff", ""]},
  {"n": 9, "from": "ip2", "to": "p34", "type": "fold", "short": "Miura map", "ev": "exact", "text": "At the ODE level, the Miura map $u(s) = 2^{1/3}\\bigl(y'(x) + \\varepsilon y(x)^2 + \\frac{x}{2}\\bigr)$ ($x = -2^{1/3}s$, $\\varepsilon \\in \\{\\pm 1\\}$) maps Painlevé II with parameter $\\alpha_{\\mathrm{II}} = \\frac{1}{2} - \\varepsilon\\alpha$ to Painlevé XXXIV with exponent $\\alpha$, and inverts via $y(x) = -2^{-1/3}\\frac{u'(s) + \\varepsilon\\alpha}{2u(s)}$ wherever $u(s) \\neq 0$ (singular on the Airy solution $u \\equiv 0$). At the RHP level, a rotated squaring gauge $\\zeta = -(2^{1/3}\\xi)^2$ restricts the $2$-parameter inhomogeneous Painlevé II Stokes manifold to the corresponding $0$-/$1$-parameter Painlevé XXXIV slice.", "refs": ["IKO2008", "IKO2009"], "via": [], "lean": ["PainleveXXXIVMiura", "IsP2Solution.miura", "ODE Miura map in both directions (see also IsP34Solution.miura for u ≠ 0), not the RHP matrix fold"]},
  {"n": 10, "from": "p2", "to": "pc", "type": "limit", "short": "s → −∞ (Ablowitz–Segur)", "ev": "paper", "text": "For the Ablowitz–Segur solutions ($s_1 = -s_3 = k \\in (-1, 1)$, $s_2 = 0$), as $s \\to -\\infty$ the phase $\\frac{4}{3}\\zeta^3 + s\\zeta$ has two real stationary points $\\pm\\frac{1}{2}\\sqrt{-s}$, and local parametrices near each saddle are parabolic cylinder models.", "refs": ["FIKN2006", "DeiftZhou1993"], "via": []},
  {"n": 11, "from": "p34", "to": "airy", "type": "parameter", "short": "α = 0, b = 1", "ev": "exact", "text": "Without the root ($\\alpha = 0$) and with $b = 1$ (the $(1,2)$ entry of $J_1$), the solution is $\\bigl(\\begin{smallmatrix}1&0\\\\ \\ii s^2/4&1\\end{smallmatrix}\\bigr)$ times the entire Airy sector matrix selected by the unshifted sector of $\\zeta$ and evaluated at $\\zeta + s$. Equivalently, it equals $\\Psi_{\\mathrm{Ai}}(\\zeta+s)$ up to a constant jump factor on the right in the strips between the rays from $0$ and from $-s$.", "refs": ["IKO2008"], "via": [[737, 578], [695, 714]], "lean": ["DegenerationP34Airy", "p34_eq_airy", "see also p34Airy_isSolution for existence for every s ∈ C"]},
  {"n": 12, "from": "p34", "to": "airy", "type": "limit", "short": "s → +∞ (b = 1)", "ev": "paper", "text": "For the distinguished full-line solution ($b = 1$), as $s \\to +\\infty$ the root moves away from the spectrum, and at the soft edge the local parametrix is the Airy model.", "refs": ["IKO2009"], "via": [[737, 578], [695, 714]]},
  {"n": 13, "from": "p34", "to": "bo", "type": "limit", "short": "s → −∞ (b = 1)", "ev": "paper", "text": "For $b = 1$, as $s \\to -\\infty$ the root $|x|^\\alpha$ moves into the bulk, where the local parametrix is the Bessel-origin ($\\beta = 0$) model with Chapter 4 parameter $\\alpha_{\\mathrm{CH}} = \\alpha/2$, i.e. Bessel functions of order $\\frac{\\alpha \\pm 1}{2}$. The soft edge, now far away, is an Airy point.", "refs": ["IKO2009"], "via": []},
  {"n": 14, "from": "p3", "to": "bessel", "type": "limit", "short": "s → 0⁺", "ev": "paper", "text": "As $s \\to 0^+$ the essential singularity disappears and, away from the origin (and for the limiting correlation kernel, [XuDaiZhao2014, Thm. 2]), the hard-edge Bessel parametrix is recovered.", "refs": ["XuDaiZhao2014"], "via": []},
  {"n": 15, "from": "p3", "to": "airy", "type": "limit", "short": "s → +∞", "ev": "paper", "text": "As $s \\to +\\infty$ the essential singularity pushes the spectrum away from the wall; after recentering and rescaling around the emerging soft edge ([XuDaiZhao2014, Thm. 3]), the correlation kernel converges to the Airy kernel.", "refs": ["XuDaiZhao2014"], "via": [[615, 714]]},
  {"n": 16, "from": "p4", "to": "pc", "type": "parameter", "short": "ν = c₀ = 0 (solvable)", "ev": "exact", "text": "With trivial monodromy at $\\xi = 0$ ($\\nu = c_0 = 0$, $C_0 = I$) and compatible solvable parabolic-cylinder Stokes data (Miller's complex-parameter form with $\\kappa = \\ii p$), the singular point disappears and $\\Psi(\\xi; s)$ equals $\\ee^{\\frac{\\ii}{2}s^2\\sigma_3}$ times the entire Miller sector matrix selected by $\\arg\\xi$ and evaluated at $\\xi + s$. On the focusing slice, it equals $2^{\\kappa\\sigma_3/2}\\ee^{\\frac{\\ii}{2}s^2\\sigma_3}$ times the $\\sigma_1$-conjugated focusing $\\Psi^{\\mathrm{PC}}(\\sqrt{2}(\\xi+s); \\overline{r_0})$, with strip constants on the right for $s \\neq 0$.", "refs": ["FIKN2006"], "via": [[789, 306], [902, 442]], "lean": ["PainleveIVReduction", "pivPCSol_isSolution", "requires solvable compatible MillerCoeff data, κ = ip, C₀ = I"]},
  {"n": 17, "from": "p1", "to": "airy", "type": "limit", "short": "s → −∞", "ev": "paper", "text": "For the tritronquée solution of $\\mathrm{P}_{\\mathrm{I}}$, as $s \\to -\\infty$ the double critical point splits and a simple turning point is left, which is an Airy point. For the fourth-order companion $\\mathrm{P}_{\\mathrm{I}}^{(2)}$, Airy local models similarly arise in the algebraic regime and at separated branch points of the elliptic regime ([Claeys2010]).", "refs": ["Kapaev2004", "Claeys2010"], "via": [[100, 578], [324, 714]]},
  {"n": 18, "from": "het", "to": "tac", "type": "parameter", "short": "α = −1/2", "ev": "exact", "text": "For $\\alpha = -\\frac{1}{2}$ (so $\\nu = 0$, forcing $c = 0$), the singularity at $\\zeta = 0$ disappears. For $r_1 = r_2 = 1$ and $s_1 = s_2 = s$ (or with time rescaled by $\\tau_{\\mathrm{tac}} = r^{-2}\\tau_{\\mathrm{htac}}$ when $r_1 = r_2 = r > 0$), the model coincides with the symmetric soft-edge tacnode ($\\lambda = 1$).", "refs": ["Delvaux2013", "DKZ2011"], "via": [], "lean": ["DegenerationHardEdgeTacnode", "htac_zero_isSolution_iff", "equivalence with unit-determinant tacRHP at common (r₁, r₂, s₁, s₂, τ)"]},
  {"n": 19, "from": "het", "to": "bessel", "type": "rank", "short": "s → +∞ (τ = 0)", "ev": "paper", "text": "In the symmetric $\\tau = 0$ regime as $s \\to +\\infty$, the $4\\times 4$ problem decouples; at the wall one constructs a $4\\times 4$ modified Bessel local parametrix ([Delvaux2013, §3.3]) yielding the hard-edge Bessel kernel.", "refs": ["Delvaux2013"], "via": [[524, 170], [395, 306], [334, 442], [348, 578]]},
  {"n": 20, "from": "het", "to": "airy", "type": "rank", "short": "s → +∞ (τ = 0)", "ev": "paper", "text": "In the same $\\tau = 0$, $s \\to +\\infty$ limit, the rescaled soft edges near $\\pm 2$ are described by Airy local parametrices ([Delvaux2013, §3.4]).", "refs": ["Delvaux2013"], "via": [[1014, 170], [1014, 306], [998, 442], [983, 578], [839, 714]]},
  {"n": 21, "from": "tac", "to": "pearcey", "type": "rank", "short": "double scaling limit", "ev": "paper", "text": "In a double scaling limit of the tacnode parameters ($\\sigma, \\tau \\to \\infty$ along the critical cusp scaling of [GeudensZhang2015]), the tacnode kernel converges to the Pearcey kernel.", "refs": ["GeudensZhang2015"], "via": []},
  {"n": 22, "from": "tac", "to": "airy", "type": "rank", "short": "σ → +∞", "ev": "paper", "text": "As the separation parameter $\\sigma \\to +\\infty$ (with the other tacnode parameters fixed; e.g. $r_1 = r_2 = 1$ and $\\sigma = 2s - \\tau^2 \\to +\\infty$), the two groups of paths decouple into two Airy processes up to exponentially small terms ([DKZ2011], [Girotti2014, Thm. 2.2]).", "refs": ["DKZ2011", "Girotti2014"], "via": [[993, 306], [977, 442], [962, 578], [812, 714]]},
  {"n": 23, "from": "pearcey", "to": "airy", "type": "rank", "short": "along the cusp", "ev": "paper", "text": "Far from the critical time, along either branch of the cusp, the Pearcey process becomes the Airy process.", "refs": ["BertolaCafasso2012"], "via": [[927, 442], [941, 578], [785, 714]]},
  {"n": 24, "from": "hep", "to": "airy", "type": "rank", "short": "neighbouring regime (t < t*)", "ev": "paper", "text": "Neighbouring fixed-time regime of the same squared-Bessel path ensemble: for fixed $t < t^*$ (before the critical time when paths reach the wall, [KMFW2009, Thm. 2.7], [KMFW2011]), the lowest path ends at an ordinary soft edge governed by the Airy kernel.", "refs": ["KMFW2009", "KMFW2011"], "via": [[76, 306], [30, 442], [76, 578], [298, 714]]},
  {"n": 25, "from": "hep", "to": "bessel", "type": "rank", "short": "neighbouring regime (t > t*)", "ev": "paper", "text": "Neighbouring fixed-time regime of the same squared-Bessel path ensemble: for fixed $t > t^*$ (after the paths touch the wall, [KMFW2009, Thm. 2.8–2.9], [KMFW2011]), the wall is an ordinary hard edge governed by the Bessel kernel.", "refs": ["KMFW2009", "KMFW2011"], "via": [[320, 306], [311, 442], [330, 578]]}
 ]
};

/* Renderer. Draws the full scheme into [data-degen-map], the list of arrows into
 * [data-degen-list], and the part of one chapter into [data-degen-chapter="<folder number>"].
 * Load before site.js, so that KaTeX typesets the formulas inserted here. */
(function () {
  "use strict";
  const D = window.LLP_DEGENERATIONS;
  const me = document.currentScript;
  const ROOT = me ? me.getAttribute("src").replace(/assets\/degenerations\.js.*$/, "") : "";
  const NS = "http://www.w3.org/2000/svg";
  const BW = 172, BH = 50;

  function el(tag, attrs, parent, text) {
    const e = document.createElementNS(NS, tag);
    for (const k in attrs || {}) e.setAttribute(k, attrs[k]);
    if (text !== undefined) e.textContent = text;
    if (parent) parent.appendChild(e);
    return e;
  }
  const esc = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  const kindName = { regular: "Regular model", transition: "Transition model", special: "Special case, in Chapter 4" };
  const numName = (n) => "Chapter " + n.chapter + " · " + n.name;

  /* ---------- tooltip */
  let tip;
  function bindTip(node, title, body) {
    function move(ev) {
      const w = tip.offsetWidth, h = tip.offsetHeight;
      tip.style.left = Math.max(6, Math.min(ev.clientX + 14, window.innerWidth - w - 8)) + "px";
      tip.style.top = (ev.clientY + 18 + h > window.innerHeight ? ev.clientY - h - 12 : ev.clientY + 18) + "px";
    }
    node.addEventListener("mouseenter", (ev) => {
      if (!tip) {
        tip = document.createElement("div");
        tip.className = "degen-tip";
        tip.setAttribute("aria-hidden", "true");
        document.body.appendChild(tip);
      }
      tip.innerHTML = "<strong>" + esc(title) + "</strong>" + body.map((b) => "<div>" + esc(b) + "</div>").join("");
      tip.style.display = "block";
      move(ev);
    });
    node.addEventListener("mousemove", move);
    node.addEventListener("mouseleave", () => { tip.style.display = "none"; });
  }

  /* ---------- pieces */
  let uid = 0;
  function newSvg(host, w, h, label) {
    const svg = el("svg", { viewBox: "0 0 " + w + " " + h, class: "degen-svg", role: "group", "aria-label": label }, host);
    const defs = el("defs", {}, svg);
    const id = "dg" + (++uid);
    for (const t in D.types) {
      const m = el("marker", { id: id + "-" + t, viewBox: "0 0 10 10", refX: 8, refY: 5, markerWidth: 9, markerHeight: 9, markerUnits: "userSpaceOnUse", orient: "auto-start-reverse" }, defs);
      el("path", { d: "M0,0.8 L9,5 L0,9.2 z", class: "degen-head t-" + t }, m);
    }
    svg.markerBase = id;
    return svg;
  }
  function box(svg, id, x, y, current) {
    const n = D.nodes[id];
    const a = el("a", { href: ROOT + n.href, class: "degen-node k-" + n.kind + (current ? " is-current" : ""), "data-node": id, "aria-label": numName(n) }, svg);
    el("rect", { class: "box", x: x - BW / 2, y: y - BH / 2, width: BW, height: BH, rx: 6 }, a);
    el("path", { class: "bar", d: "M" + (x - BW / 2 + 5) + "," + (y - BH / 2) + " h-0.5 a4.5,6 0 0 0 -4.5,6 v" + (BH - 12) + " a4.5,6 0 0 0 4.5,6 h0.5 z" }, a);
    const t = el("text", { class: "nm", x: x - BW / 2 + 13, y: y - 3 }, a, n.name);
    if (n.name.length > 21) { t.setAttribute("textLength", BW - 34); t.setAttribute("lengthAdjust", "spacingAndGlyphs"); }
    el("text", { class: "sub", x: x - BW / 2 + 13, y: y + 14 }, a, (id === "bo" ? "" : n.chapter + " · ") + n.sub);
    el("text", { class: "chev", x: x + BW / 2 - 13, y: y + 7 }, a, "›");
    bindTip(a, numName(n), [n.sub, kindName[n.kind]]);
    return a;
  }
  function edge(svg, e, d, href) {
    const g = el("a", { class: "degen-edge t-" + e.type, "data-from": e.from, "data-to": e.to, href: href,
      "aria-label": "Arrow " + e.n + ": " + D.nodes[e.from].name + " to " + D.nodes[e.to].name + ", " + e.short }, svg);
    el("path", { class: "hit", d: d }, g);
    const p = el("path", { class: "line", d: d, "marker-end": "url(#" + (svg.markerBase || svg.ownerSVGElement.markerBase) + "-" + e.type + ")" }, g);
    if (e.both) p.setAttribute("marker-start", "url(#" + (svg.markerBase || svg.ownerSVGElement.markerBase) + "-" + e.type + ")");
    bindTip(g, D.nodes[e.from].name + " → " + D.nodes[e.to].name, [e.short, D.types[e.type], D.evidence[e.ev]]);
    return g;
  }
  function badge(g, x, y, n) {
    el("circle", { class: "num", cx: x, cy: y, r: 9.5 }, g);
    el("text", { class: "numt", x: x, y: y + 3.8 }, g, n);
  }

  /* ---------- full map */
  function drawMap(host) {
    const svg = newSvg(host, D.size[0], D.size[1], "Degeneration scheme of the local parametrices");
    const out = {}, inc = {};
    const seen = {};
    const items = D.edges.map((e) => {
      const a = D.nodes[e.from], b = D.nodes[e.to];
      const key = e.from + ">" + e.to, twins = D.edges.filter((f) => f.from === e.from && f.to === e.to).length;
      const idx = seen[key] = (seen[key] === undefined ? 0 : seen[key] + 1);
      const off = twins > 1 ? (idx ? 5 : -5) : 0;
      const via = e.via.map((p) => [p[0] + off, p[1]]);
      const it = { e: e, a: a, b: b, via: via, off: off };
      (out[e.from] = out[e.from] || []).push(it);
      (inc[e.to] = inc[e.to] || []).push(it);
      return it;
    });
    const spread = (list, end, node) => {
      const next = (i) => (end === "s" ? (i.via.length ? i.via[0][0] : i.b.x + i.off) : (i.via.length ? i.via[i.via.length - 1][0] : i.a.x + i.off));
      list.sort((p, q) => next(p) - next(q));
      const step = Math.min(28, (BW - 28) / Math.max(1, list.length));
      list.forEach((i, k) => { i[end] = node.x + (k - (list.length - 1) / 2) * step; i[end + "k"] = k; });
    };
    for (const k in out) spread(out[k], "s", D.nodes[k]);
    for (const k in inc) spread(inc[k], "t", D.nodes[k]);
    /* stagger bend heights of multiple arrows converging on one box from the same side */
    for (const k in inc) {
      const prevX = (i) => (i.via.length ? i.via[i.via.length - 1][0] : i.s);
      const leftIn = inc[k].filter((i) => prevX(i) < i.t - 40).sort((p, q) => p.t - q.t);
      const rightIn = inc[k].filter((i) => prevX(i) > i.t + 40).sort((p, q) => q.t - p.t);
      if (leftIn.length > 1) leftIn.forEach((i, idx) => { i.lastFrac = 0.64 - 0.28 * (idx / (leftIn.length - 1)); });
      if (rightIn.length > 1) rightIn.forEach((i, idx) => { i.lastFrac = 0.64 - 0.28 * (idx / (rightIn.length - 1)); });
    }
    const layer = el("g", {}, svg), tops = el("g", {}, svg);
    const placed = [];
    const leadOut = 7, leadIn = 13;
    items.forEach((i) => {
      const up = i.b.y < i.a.y, dir = up ? -1 : 1;
      let x = i.s, y = i.a.y + dir * (BH / 2 + (i.e.both ? 3 : 0));
      let d = "M" + x + "," + y;
      y += dir * leadOut;
      d += " V" + y;
      const segs = [];
      const go = (nx, ny, frac) => {
        const m = y + (ny - y) * (frac || 0.5);
        d += " C" + x + "," + m + " " + nx + "," + m + " " + nx + "," + ny;
        segs.push([x, y, nx, ny, m]);
        x = nx; y = ny;
      };
      i.via.forEach((p) => { go(p[0], p[1] - dir * BH / 2, 0.5); y = p[1] + dir * BH / 2; d += " V" + y; });
      const endY = i.b.y - dir * (BH / 2 + 3);
      go(i.t, endY - dir * leadIn, i.lastFrac || 0.5);
      d += " V" + endY;
      const g = edge(layer, i.e, d, "#arrow-" + i.e.n);
      const s = segs[0], my = s[4];
      let bx, by;
      for (const t of [0.34, 0.6, 0.47, 0.72, 0.24, 0.54, 0.66, 0.8]) {
        const u = 1 - t;
        bx = (u * u * u + 3 * u * u * t) * s[0] + (3 * u * t * t + t * t * t) * s[2];
        by = u * u * u * s[1] + 3 * u * t * my + t * t * t * s[3];
        if (placed.every((p) => Math.hypot(p[0] - bx, p[1] - by) > 24)) break;
      }
      placed.push([bx, by]);
      g.badgeAt = [bx, by];
    });
    layer.querySelectorAll(".degen-edge").forEach((g) => {
      const n = g.getAttribute("href").replace("#arrow-", "");
      badge(g, g.badgeAt[0], g.badgeAt[1], n);
    });
    for (const id in D.nodes) if (out[id] || inc[id]) box(tops, id, D.nodes[id].x, D.nodes[id].y, false);
    tops.querySelectorAll(".degen-node").forEach((a) => {
      const id = a.getAttribute("data-node");
      /* everything that can be reached from this box, down to the last model */
      const on = () => {
        const reach = new Set([id]), todo = [id], used = new Set();
        while (todo.length) {
          const c = todo.pop();
          D.edges.forEach((e) => {
            const next = e.from === c ? e.to : e.both && e.to === c ? e.from : null;
            if (!next) return;
            used.add(String(e.n));
            if (!reach.has(next)) { reach.add(next); todo.push(next); }
          });
        }
        svg.classList.add("is-dim");
        tops.querySelectorAll(".degen-node").forEach((q) => q.classList.toggle("on", reach.has(q.getAttribute("data-node"))));
        layer.querySelectorAll(".degen-edge").forEach((g) => g.classList.toggle("on", used.has(g.getAttribute("href").replace("#arrow-", ""))));
      };
      const offf = () => { svg.classList.remove("is-dim"); svg.querySelectorAll(".on").forEach((q) => q.classList.remove("on")); };
      a.addEventListener("mouseenter", on); a.addEventListener("focus", on);
      a.addEventListener("mouseleave", offf); a.addEventListener("blur", offf);
    });
  }

  /* ---------- part of one chapter: sources on the left, targets on the right */
  function drawChapter(host, ids) {
    const inE = D.edges.filter((e) => ids.includes(e.to) && !ids.includes(e.from));
    const outE = D.edges.filter((e) => ids.includes(e.from) && !ids.includes(e.to));
    const own = D.edges.filter((e) => ids.includes(e.from) && ids.includes(e.to));
    if (!inE.length && !outE.length) return;
    const group = (list, key) => {
      const m = [];
      list.forEach((e) => { let g = m.find((q) => q.id === e[key]); if (!g) m.push(g = { id: e[key], es: [] }); g.es.push(e); });
      return m;
    };
    const L = group(inE, "from"), Rr = group(outE, "to");
    const slot = (g) => Math.max(62, g.es.length * 26 + 16);
    const hL = L.reduce((s, g) => s + slot(g), 0), hR = Rr.reduce((s, g) => s + slot(g), 0);
    const H = Math.max(hL, hR, ids.length * 110, 80) + 12;
    const labW = (es) => 14 + 5.8 * Math.max(0, ...es.map((e) => e.short.length));
    const lL = labW(inE), lR = labW(outE);
    const gapL = L.length ? lL + 80 : 0, gapR = Rr.length ? lR + 80 : 0;
    const W = (L.length ? BW + gapL : 0) + BW + (Rr.length ? BW + gapR : 0) + 8;
    const cx = 4 + (L.length ? BW + gapL : 0) + BW / 2;
    const svg = newSvg(host, W, H, "Degenerations of this chapter");
    svg.style.maxWidth = W + "px";
    const cy = {};
    ids.forEach((id, i) => { cy[id] = H / 2 + (i - (ids.length - 1) / 2) * 110; });
    const lines = el("g", {}, svg), boxes = el("g", {}, svg);
    const map = ROOT + "degenerations.html#arrow-";
    const side = (list, total, left) => {
      let y = (H - total) / 2;
      const all = list.reduce((s, g) => s + g.es.length, 0);
      const cnt = {}, tot = {};
      list.forEach((g) => g.es.forEach((e) => { const c = left ? e.to : e.from; tot[c] = (tot[c] || 0) + 1; }));
      list.forEach((g) => {
        const h = slot(g), yc = y + h / 2; y += h;
        const bx = left ? 4 + BW / 2 : W - 4 - BW / 2;
        box(boxes, g.id, bx, yc, false);
        g.es.forEach((e, i) => {
          const c = left ? e.to : e.from;
          const k = cnt[c] = (cnt[c] === undefined ? 0 : cnt[c] + 1);
          const yb = yc + (i - (g.es.length - 1) / 2) * 24;
          const step = Math.min(12, (BH - 10) / Math.max(1, tot[c]));
          const yo = cy[c] + (k - (tot[c] - 1) / 2) * step;
          const pad = e.both ? 3 : 0;
          const x1 = left ? 4 + BW + pad : cx + BW / 2 + pad, x2 = left ? cx - BW / 2 - 3 : W - 4 - BW - 3;
          const y1 = left ? yb : yo, y2 = left ? yo : yb;
          const xa = left ? x1 + lL : x1, xb = left ? x2 : x2 - lR, m = (xa + xb) / 2;
          const gg = edge(lines, e, "M" + x1 + "," + y1 + " H" + xa + " C" + m + "," + y1 + " " + m + "," + y2 + " " + xb + "," + y2 + " H" + x2, map + e.n);
          el("text", { class: "lab", x: left ? x1 + 10 : x2 - 10, y: yb - 5, "text-anchor": left ? "start" : "end" }, gg, e.short);
        });
      });
      return all;
    };
    side(L, hL, true); side(Rr, hR, false);
    own.forEach((e) => {
      const y1 = cy[e.from] + BH / 2, y2 = cy[e.to] - BH / 2 - 3;
      const gg = edge(lines, e, "M" + cx + "," + y1 + " V" + y2, map + e.n);
      el("text", { class: "lab", x: cx + 9, y: (y1 + y2) / 2 + 4 }, gg, e.short);
    });
    ids.forEach((id) => box(boxes, id, cx, cy[id], true));
  }

  /* ---------- text */
  const refs = (e, base) => e.refs.map((r) => '<a href="' + (base === "#references" ? base : base + r) + '">[' + r + "]</a>").join(" ");
  const linkRefs = (s, base) => esc(s).replace(/\[([A-Z]\w+\d{4}|dlmf)\]/g, (m, r) => '<a href="' + (base === "#references" ? base : base + r) + '">[' + r + "]</a>");
  const nodeLink = (id) => '<a href="' + ROOT + D.nodes[id].href + '">' + D.nodes[id].name + "</a>";
  const leanMark = (e) => !e.lean ? "" : ' <a class="degen-lean" href="' + ROOT + "lean/src/LocalParametrices/Model/" + e.lean[0] + ".html#" + e.lean[1] + '" title="' + e.lean[1] + '">checked in Lean</a>' +
    (e.lean[2] ? ' <span class="degen-ev-note">(' + e.lean[2] + ")</span>" : "");
  const swatch = (t) => '<svg class="degen-sw" viewBox="0 0 34 10" aria-hidden="true"><path class="line t-' + t + '" d="M1,5 H33"/></svg>';

  function chapterList(host, ids) {
    const item = (e, other) => "<li><strong>" + nodeLink(other) + "</strong> <span class=\"degen-short\">" + esc(e.short) + "</span> " +
      esc(e.text) + " " + refs(e, "#references") + ' <span class="degen-ev ev-' + e.ev + '">' + D.evidence[e.ev] + "</span>" + leanMark(e) + "</li>";
    const outE = D.edges.filter((e) => ids.includes(e.from)), inE = D.edges.filter((e) => ids.includes(e.to) && !ids.includes(e.from));
    let h = "";
    if (outE.length) h += "<h3>This model degenerates to</h3><ul class=\"degen-list\">" + outE.map((e) => item(e, e.to)).join("") + "</ul>";
    if (inE.length) h += "<h3>This model is a degeneration of</h3><ul class=\"degen-list\">" + inE.map((e) => item(e, e.from)).join("") + "</ul>";
    ids.forEach((id) => { if (D.nodes[id].note) h += "<p>" + linkRefs(D.nodes[id].note, "#references") + "</p>"; });
    host.insertAdjacentHTML("beforeend", h);
  }
  function fullList(host) {
    host.innerHTML = '<div class="table-wrap"><table class="data-table degen-table"><thead><tr><th>No.</th><th>From</th><th>To</th><th>How</th><th>Statement and references</th></tr></thead><tbody>' +
      D.edges.map((e) => '<tr id="arrow-' + e.n + '"><td>' + e.n + "</td><td>" + nodeLink(e.from) + "</td><td>" + nodeLink(e.to) + "</td><td>" + swatch(e.type) + "<br>" + esc(e.short) +
        "</td><td>" + esc(e.text) + " " + refs(e, "#ref-") + ' <span class="degen-ev ev-' + e.ev + '">' + D.evidence[e.ev] + "</span>" + leanMark(e) + "</td></tr>").join("") + "</tbody></table></div>";
  }
  function legend(host) {
    host.innerHTML = '<span><i class="degen-key k-regular"></i>Regular</span><span><i class="degen-key k-transition"></i>Transition</span><span><i class="degen-key k-special"></i>Special case inside a chapter</span>' +
      Object.keys(D.types).map((t) => "<span>" + swatch(t) + D.types[t] + "</span>").join("");
  }

  function init() {
    document.querySelectorAll("[data-degen-map]").forEach(drawMap);
    document.querySelectorAll("[data-degen-legend]").forEach(legend);
    document.querySelectorAll("[data-degen-list]").forEach(fullList);
    document.querySelectorAll("[data-degen-chapter]").forEach((h) => {
      const f = h.getAttribute("data-degen-chapter");
      const ids = Object.keys(D.nodes).filter((k) => D.nodes[k].href.indexOf("chapters/" + f + "-") === 0);
      const frame = document.createElement("div");
      frame.className = "degen-frame degen-frame-chapter";
      drawChapter(frame, ids);
      if (frame.firstChild) h.appendChild(frame);
      chapterList(h, ids);
    });
    if (location.hash.indexOf("#arrow-") === 0) {
      const t = document.getElementById(location.hash.slice(1));
      if (t) window.addEventListener("load", () => t.scrollIntoView());
    }
  }
  init();
})();
